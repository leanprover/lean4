// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Have
// Imports: public import Lean.Meta.Sym.Simp.Lambda import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.ReplaceS import Lean.Meta.Sym.AbstractS import Lean.Meta.Sym.InferType import Lean.Meta.AppBuilder import Lean.Meta.HaveTelescope import Lean.Util.CollectFVars import Init.Omega import Init.While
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* l_EStateM_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkLambdaFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_zetaUnused(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simpLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_letNondep_x21(lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2;
static const lean_array_object l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult;
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1_spec__1(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Data.DTreeMap.Internal.Queries"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Std.DTreeMap.Internal.Impl.Const.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Key is not present in map"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Sym_Simp_toBetaApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_Simp_toBetaApp___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_toBetaApp___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_toBetaApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_toBetaApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_consumeForallN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Sym.Simp.Have"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "_private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.elimAuxApps"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "assertion violation: numArgs == expectedNumArgs\n            "};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.toHave.go"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "_private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.toHave"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "congrFun'"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(219, 239, 156, 219, 118, 185, 235, 192)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.Sym.Simp.Have.0.Lean.Meta.Sym.Simp.simpBetaApp.go"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLet_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLet_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_simpLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_simpLambda___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_simpLet___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_simpLet___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_9_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__3));
v___x_10_ = lean_box(0);
v___x_11_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2, &l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2_once, _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__2);
v___x_12_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_10_);
lean_ctor_set(v___x_12_, 2, v___x_11_);
lean_ctor_set(v___x_12_, 3, v___x_11_);
lean_ctor_set(v___x_12_, 4, v___x_9_);
lean_ctor_set(v___x_12_, 5, v___x_11_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4, &l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4_once, _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default___closed__4);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default;
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1_spec__1(lean_object* v_msg_15_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_panic_fn_borrowed(v___x_16_, v_msg_15_);
return v___x_17_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_21_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__2));
v___x_22_ = lean_unsigned_to_nat(13u);
v___x_23_ = lean_unsigned_to_nat(227u);
v___x_24_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__1));
v___x_25_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__0));
v___x_26_ = l_mkPanicMessageWithDecl(v___x_25_, v___x_24_, v___x_23_, v___x_22_, v___x_21_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(lean_object* v_t_27_, lean_object* v_k_28_){
_start:
{
if (!lean_is_scalar(v_t_27_))
{
lean_object* v_k_29_; lean_object* v_v_30_; lean_object* v_l_31_; lean_object* v_r_32_; uint8_t v___x_33_; 
v_k_29_ = lean_ctor_get(v_t_27_, 1);
v_v_30_ = lean_ctor_get(v_t_27_, 2);
v_l_31_ = lean_ctor_get(v_t_27_, 3);
v_r_32_ = lean_ctor_get(v_t_27_, 4);
v___x_33_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_28_, v_k_29_);
switch(v___x_33_)
{
case 0:
{
v_t_27_ = v_l_31_;
goto _start;
}
case 1:
{
lean_inc(v_v_30_);
return v_v_30_;
}
case 2:
{
v_t_27_ = v_r_32_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___closed__3);
v___x_37_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1_spec__1(v___x_36_);
return v___x_37_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1___boxed(lean_object* v_t_38_, lean_object* v_k_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(v_t_38_, v_k_39_);
lean_dec(v_k_39_);
lean_dec(v_t_38_);
return v_res_40_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(lean_object* v_fvarIdToPos_41_, lean_object* v_fvarId_u2081_42_, lean_object* v_fvarId_u2082_43_){
_start:
{
lean_object* v_pos_u2081_44_; lean_object* v_pos_u2082_45_; uint8_t v___x_46_; 
v_pos_u2081_44_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(v_fvarIdToPos_41_, v_fvarId_u2081_42_);
v_pos_u2082_45_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(v_fvarIdToPos_41_, v_fvarId_u2082_43_);
v___x_46_ = lean_nat_dec_lt(v_pos_u2081_44_, v_pos_u2082_45_);
lean_dec(v_pos_u2082_45_);
lean_dec(v_pos_u2081_44_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0___boxed(lean_object* v_fvarIdToPos_47_, lean_object* v_fvarId_u2081_48_, lean_object* v_fvarId_u2082_49_){
_start:
{
uint8_t v_res_50_; lean_object* v_r_51_; 
v_res_50_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(v_fvarIdToPos_47_, v_fvarId_u2081_48_, v_fvarId_u2082_49_);
lean_dec(v_fvarId_u2082_49_);
lean_dec(v_fvarId_u2081_48_);
lean_dec(v_fvarIdToPos_47_);
v_r_51_ = lean_box(v_res_50_);
return v_r_51_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg(lean_object* v_k_52_, lean_object* v_t_53_){
_start:
{
if (!lean_is_scalar(v_t_53_))
{
lean_object* v_k_54_; lean_object* v_l_55_; lean_object* v_r_56_; uint8_t v___x_57_; 
v_k_54_ = lean_ctor_get(v_t_53_, 1);
v_l_55_ = lean_ctor_get(v_t_53_, 3);
v_r_56_ = lean_ctor_get(v_t_53_, 4);
v___x_57_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_52_, v_k_54_);
switch(v___x_57_)
{
case 0:
{
v_t_53_ = v_l_55_;
goto _start;
}
case 1:
{
uint8_t v___x_59_; 
v___x_59_ = 1;
return v___x_59_;
}
case 2:
{
v_t_53_ = v_r_56_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg___boxed(lean_object* v_k_62_, lean_object* v_t_63_){
_start:
{
uint8_t v_res_64_; lean_object* v_r_65_; 
v_res_64_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg(v_k_62_, v_t_63_);
lean_dec(v_t_63_);
lean_dec(v_k_62_);
v_r_65_ = lean_box(v_res_64_);
return v_r_65_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3(lean_object* v_fvarIdToPos_66_, lean_object* v_as_67_, size_t v_i_68_, size_t v_stop_69_, lean_object* v_b_70_){
_start:
{
lean_object* v___y_72_; uint8_t v___x_76_; 
v___x_76_ = lean_usize_dec_eq(v_i_68_, v_stop_69_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = lean_array_uget_borrowed(v_as_67_, v_i_68_);
v___x_78_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg(v___x_77_, v_fvarIdToPos_66_);
if (v___x_78_ == 0)
{
v___y_72_ = v_b_70_;
goto v___jp_71_;
}
else
{
lean_object* v___x_79_; 
lean_inc(v___x_77_);
v___x_79_ = lean_array_push(v_b_70_, v___x_77_);
v___y_72_ = v___x_79_;
goto v___jp_71_;
}
}
else
{
return v_b_70_;
}
v___jp_71_:
{
size_t v___x_73_; size_t v___x_74_; 
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_68_, v___x_73_);
v_i_68_ = v___x_74_;
v_b_70_ = v___y_72_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3___boxed(lean_object* v_fvarIdToPos_80_, lean_object* v_as_81_, lean_object* v_i_82_, lean_object* v_stop_83_, lean_object* v_b_84_){
_start:
{
size_t v_i_boxed_85_; size_t v_stop_boxed_86_; lean_object* v_res_87_; 
v_i_boxed_85_ = lean_unbox_usize(v_i_82_);
lean_dec(v_i_82_);
v_stop_boxed_86_ = lean_unbox_usize(v_stop_83_);
lean_dec(v_stop_83_);
v_res_87_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3(v_fvarIdToPos_80_, v_as_81_, v_i_boxed_85_, v_stop_boxed_86_, v_b_84_);
lean_dec_ref(v_as_81_);
lean_dec(v_fvarIdToPos_80_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(lean_object* v_fvarIdToPos_88_, lean_object* v_as_89_, size_t v_lo_90_, size_t v_hi_91_, size_t v_i_92_, size_t v_k_93_){
_start:
{
uint8_t v___x_94_; 
v___x_94_ = lean_usize_dec_lt(v_k_93_, v_hi_91_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; 
v___x_95_ = lean_usize_dec_eq(v_lo_90_, v_hi_91_);
if (v___x_95_ == 0)
{
lean_object* v_as_96_; uint8_t v___x_97_; 
v_as_96_ = lean_array_uswap(v_as_89_, v_i_92_, v_hi_91_);
v___x_97_ = lean_usize_dec_le(v_hi_91_, v_i_92_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; size_t v___x_99_; size_t v___x_100_; 
v___x_98_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(v_fvarIdToPos_88_, v_as_96_, v_lo_90_, v_i_92_, v_lo_90_, v_lo_90_);
v___x_99_ = ((size_t)1ULL);
v___x_100_ = lean_usize_add(v_i_92_, v___x_99_);
v_as_89_ = v___x_98_;
v_lo_90_ = v___x_100_;
v_i_92_ = v___x_100_;
v_k_93_ = v___x_100_;
goto _start;
}
else
{
return v_as_96_;
}
}
else
{
return v_as_89_;
}
}
else
{
lean_object* v___y_103_; uint8_t v___x_115_; 
v___x_115_ = lean_usize_dec_eq(v_k_93_, v_lo_90_);
if (v___x_115_ == 0)
{
v___y_103_ = v_as_89_;
goto v___jp_102_;
}
else
{
size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; size_t v_mid_119_; lean_object* v___y_121_; lean_object* v___y_127_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_116_ = lean_usize_sub(v_hi_91_, v_lo_90_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_shift_right(v___x_116_, v___x_117_);
v_mid_119_ = lean_usize_add(v_lo_90_, v___x_118_);
v___x_132_ = lean_array_uget_borrowed(v_as_89_, v_mid_119_);
v___x_133_ = lean_array_uget_borrowed(v_as_89_, v_lo_90_);
v___x_134_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(v_fvarIdToPos_88_, v___x_132_, v___x_133_);
if (v___x_134_ == 0)
{
v___y_127_ = v_as_89_;
goto v___jp_126_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_array_uswap(v_as_89_, v_lo_90_, v_mid_119_);
v___y_127_ = v___x_135_;
goto v___jp_126_;
}
v___jp_120_:
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_122_ = lean_array_uget_borrowed(v___y_121_, v_mid_119_);
v___x_123_ = lean_array_uget_borrowed(v___y_121_, v_hi_91_);
v___x_124_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(v_fvarIdToPos_88_, v___x_122_, v___x_123_);
if (v___x_124_ == 0)
{
v___y_103_ = v___y_121_;
goto v___jp_102_;
}
else
{
lean_object* v___x_125_; 
v___x_125_ = lean_array_uswap(v___y_121_, v_mid_119_, v_hi_91_);
v___y_103_ = v___x_125_;
goto v___jp_102_;
}
}
v___jp_126_:
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v___x_128_ = lean_array_uget_borrowed(v___y_127_, v_hi_91_);
v___x_129_ = lean_array_uget_borrowed(v___y_127_, v_lo_90_);
v___x_130_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(v_fvarIdToPos_88_, v___x_128_, v___x_129_);
if (v___x_130_ == 0)
{
v___y_121_ = v___y_127_;
goto v___jp_120_;
}
else
{
lean_object* v___x_131_; 
v___x_131_ = lean_array_uswap(v___y_127_, v_lo_90_, v_hi_91_);
v___y_121_ = v___x_131_;
goto v___jp_120_;
}
}
}
v___jp_102_:
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_104_ = lean_array_uget_borrowed(v___y_103_, v_k_93_);
v___x_105_ = lean_array_uget_borrowed(v___y_103_, v_hi_91_);
v___x_106_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0(v_fvarIdToPos_88_, v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
size_t v___x_107_; size_t v___x_108_; 
v___x_107_ = ((size_t)1ULL);
v___x_108_ = lean_usize_add(v_k_93_, v___x_107_);
v_as_89_ = v___y_103_;
v_k_93_ = v___x_108_;
goto _start;
}
else
{
lean_object* v___x_110_; size_t v___x_111_; size_t v___x_112_; size_t v___x_113_; 
v___x_110_ = lean_array_uswap(v___y_103_, v_i_92_, v_k_93_);
v___x_111_ = ((size_t)1ULL);
v___x_112_ = lean_usize_add(v_i_92_, v___x_111_);
v___x_113_ = lean_usize_add(v_k_93_, v___x_111_);
v_as_89_ = v___x_110_;
v_i_92_ = v___x_112_;
v_k_93_ = v___x_113_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg___boxed(lean_object* v_fvarIdToPos_136_, lean_object* v_as_137_, lean_object* v_lo_138_, lean_object* v_hi_139_, lean_object* v_i_140_, lean_object* v_k_141_){
_start:
{
size_t v_lo_boxed_142_; size_t v_hi_boxed_143_; size_t v_i_boxed_144_; size_t v_k_boxed_145_; lean_object* v_res_146_; 
v_lo_boxed_142_ = lean_unbox_usize(v_lo_138_);
lean_dec(v_lo_138_);
v_hi_boxed_143_ = lean_unbox_usize(v_hi_139_);
lean_dec(v_hi_139_);
v_i_boxed_144_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_k_boxed_145_ = lean_unbox_usize(v_k_141_);
lean_dec(v_k_141_);
v_res_146_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(v_fvarIdToPos_136_, v_as_137_, v_lo_boxed_142_, v_hi_boxed_143_, v_i_boxed_144_, v_k_boxed_145_);
lean_dec(v_fvarIdToPos_136_);
return v_res_146_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__0));
v___x_150_ = lean_box(1);
v___x_151_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_150_, v___x_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt(lean_object* v_e_152_, lean_object* v_fvarIdToPos_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v_s_157_; lean_object* v_fvarIds_158_; lean_object* v___f_159_; lean_object* v___y_161_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_179_; lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_154_ = lean_unsigned_to_nat(0u);
v___x_155_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__0));
v___x_156_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___closed__1);
v_s_157_ = l_Lean_collectFVars(v___x_156_, v_e_152_);
v_fvarIds_158_ = lean_ctor_get(v_s_157_, 2);
lean_inc_ref(v_fvarIds_158_);
lean_dec_ref(v_s_157_);
lean_inc(v_fvarIdToPos_153_);
v___f_159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt___lam__0___boxed), 3, 1);
lean_closure_set(v___f_159_, 0, v_fvarIdToPos_153_);
v___x_185_ = lean_array_get_size(v_fvarIds_158_);
v___x_186_ = lean_nat_dec_lt(v___x_154_, v___x_185_);
if (v___x_186_ == 0)
{
lean_dec_ref(v_fvarIds_158_);
v___y_179_ = v___x_155_;
goto v___jp_178_;
}
else
{
size_t v___x_187_; size_t v___x_188_; lean_object* v___x_189_; 
v___x_187_ = ((size_t)0ULL);
v___x_188_ = lean_usize_of_nat(v___x_185_);
v___x_189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__3(v_fvarIdToPos_153_, v_fvarIds_158_, v___x_187_, v___x_188_, v___x_155_);
lean_dec_ref(v_fvarIds_158_);
v___y_179_ = v___x_189_;
goto v___jp_178_;
}
v___jp_160_:
{
size_t v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_165_ = lean_usize_of_nat(v___y_162_);
v___x_166_ = lean_usize_to_nat(v___x_165_);
v___x_167_ = lean_nat_dec_eq(v___x_166_, v___y_162_);
lean_dec(v___x_166_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; 
lean_dec(v_fvarIdToPos_153_);
v___x_168_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_159_, v___y_162_, v___y_163_, v___y_161_, v___y_164_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_164_);
lean_dec(v___y_162_);
return v___x_168_;
}
else
{
size_t v_lo_169_; size_t v_hi_170_; lean_object* v___x_171_; 
lean_dec(v___y_162_);
lean_dec_ref(v___f_159_);
v_lo_169_ = lean_usize_of_nat(v___y_161_);
lean_dec(v___y_161_);
v_hi_170_ = lean_usize_of_nat(v___y_164_);
lean_dec(v___y_164_);
v___x_171_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(v_fvarIdToPos_153_, v___y_163_, v_lo_169_, v_hi_170_, v_lo_169_, v_lo_169_);
lean_dec(v_fvarIdToPos_153_);
return v___x_171_;
}
}
v___jp_172_:
{
uint8_t v___x_177_; 
v___x_177_ = lean_nat_dec_le(v___y_176_, v___y_174_);
if (v___x_177_ == 0)
{
lean_dec(v___y_174_);
lean_inc(v___y_176_);
v___y_161_ = v___y_176_;
v___y_162_ = v___y_173_;
v___y_163_ = v___y_175_;
v___y_164_ = v___y_176_;
goto v___jp_160_;
}
else
{
v___y_161_ = v___y_176_;
v___y_162_ = v___y_173_;
v___y_163_ = v___y_175_;
v___y_164_ = v___y_174_;
goto v___jp_160_;
}
}
v___jp_178_:
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = lean_array_get_size(v___y_179_);
v___x_181_ = lean_nat_dec_eq(v___x_180_, v___x_154_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_nat_sub(v___x_180_, v___x_182_);
v___x_184_ = lean_nat_dec_le(v___x_154_, v___x_183_);
if (v___x_184_ == 0)
{
lean_inc(v___x_183_);
v___y_173_ = v___x_180_;
v___y_174_ = v___x_183_;
v___y_175_ = v___y_179_;
v___y_176_ = v___x_183_;
goto v___jp_172_;
}
else
{
v___y_173_ = v___x_180_;
v___y_174_ = v___x_183_;
v___y_175_ = v___y_179_;
v___y_176_ = v___x_154_;
goto v___jp_172_;
}
}
else
{
lean_dec_ref(v___f_159_);
lean_dec(v_fvarIdToPos_153_);
return v___y_179_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0(lean_object* v_00_u03b2_190_, lean_object* v_k_191_, lean_object* v_t_192_){
_start:
{
uint8_t v___x_193_; 
v___x_193_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___redArg(v_k_191_, v_t_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0___boxed(lean_object* v_00_u03b2_194_, lean_object* v_k_195_, lean_object* v_t_196_){
_start:
{
uint8_t v_res_197_; lean_object* v_r_198_; 
v_res_197_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__0(v_00_u03b2_194_, v_k_195_, v_t_196_);
lean_dec(v_t_196_);
lean_dec(v_k_195_);
v_r_198_ = lean_box(v_res_197_);
return v_r_198_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2(lean_object* v_fvarIdToPos_199_, lean_object* v_n_200_, lean_object* v_as_201_, size_t v_lo_202_, size_t v_hi_203_, size_t v_i_204_, size_t v_k_205_, lean_object* v_hli_206_, lean_object* v_hik_207_, lean_object* v_hkh_208_, lean_object* v_hhn_209_){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___redArg(v_fvarIdToPos_199_, v_as_201_, v_lo_202_, v_hi_203_, v_i_204_, v_k_205_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2___boxed(lean_object* v_fvarIdToPos_211_, lean_object* v_n_212_, lean_object* v_as_213_, lean_object* v_lo_214_, lean_object* v_hi_215_, lean_object* v_i_216_, lean_object* v_k_217_, lean_object* v_hli_218_, lean_object* v_hik_219_, lean_object* v_hkh_220_, lean_object* v_hhn_221_){
_start:
{
size_t v_lo_boxed_222_; size_t v_hi_boxed_223_; size_t v_i_boxed_224_; size_t v_k_boxed_225_; lean_object* v_res_226_; 
v_lo_boxed_222_ = lean_unbox_usize(v_lo_214_);
lean_dec(v_lo_214_);
v_hi_boxed_223_ = lean_unbox_usize(v_hi_215_);
lean_dec(v_hi_215_);
v_i_boxed_224_ = lean_unbox_usize(v_i_216_);
lean_dec(v_i_216_);
v_k_boxed_225_ = lean_unbox_usize(v_k_217_);
lean_dec(v_k_217_);
v_res_226_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__2(v_fvarIdToPos_211_, v_n_212_, v_as_213_, v_lo_boxed_222_, v_hi_boxed_223_, v_i_boxed_224_, v_k_boxed_225_, v_hli_218_, v_hik_219_, v_hkh_220_, v_hhn_221_);
lean_dec(v_n_212_);
lean_dec(v_fvarIdToPos_211_);
return v_res_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0(lean_object* v_x_227_, uint8_t v_bi_228_, lean_object* v_t_229_, lean_object* v_b_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v___y_239_; lean_object* v___x_243_; uint8_t v_debug_244_; 
v___x_243_ = lean_st_ref_get(v___y_232_);
v_debug_244_ = lean_ctor_get_uint8(v___x_243_, sizeof(void*)*13);
lean_dec(v___x_243_);
if (v_debug_244_ == 0)
{
v___y_239_ = v___y_232_;
goto v___jp_238_;
}
else
{
lean_object* v___y_245_; uint8_t v___y_246_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_229_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_object* v___y_247_; uint8_t v___y_248_; 
lean_dec(v___y_245_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
lean_dec(v___y_247_);
v___y_239_ = v___y_232_;
goto v___jp_238_;
}
else
{
uint8_t v_tag_249_; 
lean_dec_ref(v_b_230_);
lean_dec_ref(v_t_229_);
lean_dec(v_x_227_);
v_tag_249_ = 1;
struct lean_results_1 _res = {v___y_247_, v_tag_249_};
return _res;
}
}
else
{
uint8_t v_tag_250_; 
lean_dec_ref(v_b_230_);
lean_dec_ref(v_t_229_);
lean_dec(v_x_227_);
v_tag_250_ = 1;
struct lean_results_1 _res = {v___y_245_, v_tag_250_};
return _res;
}
}
v___jp_238_:
{
lean_object* v___x_240_; 
v___x_240_ = l_Lean_Expr_forallE___override(v_x_227_, v_t_229_, v_b_230_, v_bi_228_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_240_, v___y_239_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0___boxed(lean_object* v_x_251_, lean_object* v_bi_252_, lean_object* v_t_253_, lean_object* v_b_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
uint8_t v_bi_boxed_262_; lean_object* v_res_263_; 
v_bi_boxed_262_ = lean_unbox(v_bi_252_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0(v_x_251_, v_bi_boxed_262_, v_t_253_, v_b_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
return v_res_263_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg(lean_object* v_00_u03b1s_267_, lean_object* v_i_268_, lean_object* v_00_u03b2_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_zero_277_; uint8_t v_isZero_278_; 
v_zero_277_ = lean_unsigned_to_nat(0u);
v_isZero_278_ = lean_nat_dec_eq(v_i_268_, v_zero_277_);
if (v_isZero_278_ == 1)
{
uint8_t v_tag_279_; 
lean_dec(v_i_268_);
v_tag_279_ = 0;
struct lean_results_1 _res = {v_00_u03b2_269_, v_tag_279_};
return _res;
}
else
{
lean_object* v_one_280_; lean_object* v_n_281_; lean_object* v___x_282_; uint8_t v___x_283_; lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
v_one_280_ = lean_unsigned_to_nat(1u);
v_n_281_ = lean_nat_sub(v_i_268_, v_one_280_);
lean_dec(v_i_268_);
v___x_282_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___closed__1));
v___x_283_ = 0;
v___x_284_ = lean_array_fget_borrowed(v_00_u03b1s_267_, v_n_281_);
lean_inc(v___x_284_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go_spec__0(v___x_282_, v___x_283_, v___x_284_, v_00_u03b2_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
v_i_268_ = v_n_281_;
v_00_u03b2_269_ = v___y_285_;
goto _start;
}
else
{
lean_dec(v_n_281_);
struct lean_results_1 _res = {v___y_285_, v___y_286_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg___boxed(lean_object* v_00_u03b1s_289_, lean_object* v_i_290_, lean_object* v_00_u03b2_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg(v_00_u03b1s_289_, v_i_290_, v_00_u03b2_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec_ref(v_00_u03b1s_289_);
return v_res_299_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go(lean_object* v_00_u03b1s_300_, lean_object* v_i_301_, lean_object* v_00_u03b2_302_, lean_object* v_h_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg(v_00_u03b1s_300_, v_i_301_, v_00_u03b2_302_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___boxed(lean_object* v_00_u03b1s_313_, lean_object* v_i_314_, lean_object* v_00_u03b2_315_, lean_object* v_h_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go(v_00_u03b1s_313_, v_i_314_, v_00_u03b2_315_, v_h_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec_ref(v_00_u03b1s_313_);
return v_res_324_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows(lean_object* v_00_u03b1s_325_, lean_object* v_00_u03b2_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = lean_array_get_size(v_00_u03b1s_325_);
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows_go___redArg(v_00_u03b1s_325_, v___x_334_, v_00_u03b2_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows___boxed(lean_object* v_00_u03b1s_337_, lean_object* v_00_u03b2_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows(v_00_u03b1s_337_, v_00_u03b2_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec_ref(v_00_u03b1s_337_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3(lean_object* v_fvarIdToPos_347_, lean_object* v_subst_348_, size_t v_sz_349_, size_t v_i_350_, lean_object* v_bs_351_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_lt(v_i_350_, v_sz_349_);
if (v___x_352_ == 0)
{
return v_bs_351_;
}
else
{
lean_object* v___x_353_; lean_object* v_v_354_; lean_object* v___x_355_; lean_object* v_bs_x27_356_; lean_object* v___x_357_; lean_object* v___x_358_; size_t v___x_359_; size_t v___x_360_; lean_object* v___x_361_; 
v___x_353_ = l_Lean_instInhabitedExpr;
v_v_354_ = lean_array_uget(v_bs_351_, v_i_350_);
v___x_355_ = lean_unsigned_to_nat(0u);
v_bs_x27_356_ = lean_array_uset(v_bs_351_, v_i_350_, v___x_355_);
v___x_357_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt_spec__1(v_fvarIdToPos_347_, v_v_354_);
lean_dec(v_v_354_);
v___x_358_ = lean_array_get_borrowed(v___x_353_, v_subst_348_, v___x_357_);
lean_dec(v___x_357_);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_add(v_i_350_, v___x_359_);
lean_inc(v___x_358_);
v___x_361_ = lean_array_uset(v_bs_x27_356_, v_i_350_, v___x_358_);
v_i_350_ = v___x_360_;
v_bs_351_ = v___x_361_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3___boxed(lean_object* v_fvarIdToPos_363_, lean_object* v_subst_364_, lean_object* v_sz_365_, lean_object* v_i_366_, lean_object* v_bs_367_){
_start:
{
size_t v_sz_boxed_368_; size_t v_i_boxed_369_; lean_object* v_res_370_; 
v_sz_boxed_368_ = lean_unbox_usize(v_sz_365_);
lean_dec(v_sz_365_);
v_i_boxed_369_ = lean_unbox_usize(v_i_366_);
lean_dec(v_i_366_);
v_res_370_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3(v_fvarIdToPos_363_, v_subst_364_, v_sz_boxed_368_, v_i_boxed_369_, v_bs_367_);
lean_dec_ref(v_subst_364_);
lean_dec(v_fvarIdToPos_363_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2(size_t v_sz_371_, size_t v_i_372_, lean_object* v_bs_373_){
_start:
{
uint8_t v___x_374_; 
v___x_374_ = lean_usize_dec_lt(v_i_372_, v_sz_371_);
if (v___x_374_ == 0)
{
return v_bs_373_;
}
else
{
lean_object* v_v_375_; lean_object* v___x_376_; lean_object* v_bs_x27_377_; lean_object* v___x_378_; size_t v___x_379_; size_t v___x_380_; lean_object* v___x_381_; 
v_v_375_ = lean_array_uget(v_bs_373_, v_i_372_);
v___x_376_ = lean_unsigned_to_nat(0u);
v_bs_x27_377_ = lean_array_uset(v_bs_373_, v_i_372_, v___x_376_);
v___x_378_ = l_Lean_mkFVar(v_v_375_);
v___x_379_ = ((size_t)1ULL);
v___x_380_ = lean_usize_add(v_i_372_, v___x_379_);
v___x_381_ = lean_array_uset(v_bs_x27_377_, v_i_372_, v___x_378_);
v_i_372_ = v___x_380_;
v_bs_373_ = v___x_381_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2___boxed(lean_object* v_sz_383_, lean_object* v_i_384_, lean_object* v_bs_385_){
_start:
{
size_t v_sz_boxed_386_; size_t v_i_boxed_387_; lean_object* v_res_388_; 
v_sz_boxed_386_ = lean_unbox_usize(v_sz_383_);
lean_dec(v_sz_383_);
v_i_boxed_387_ = lean_unbox_usize(v_i_384_);
lean_dec(v_i_384_);
v_res_388_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2(v_sz_boxed_386_, v_i_boxed_387_, v_bs_385_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0(lean_object* v_k_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v_b_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
lean_object* v___x_398_; 
lean_inc(v___y_396_);
lean_inc_ref(v___y_395_);
lean_inc(v___y_394_);
lean_inc_ref(v___y_393_);
lean_inc(v___y_391_);
lean_inc_ref(v___y_390_);
v___x_398_ = lean_apply_8(v_k_389_, v_b_392_, v___y_390_, v___y_391_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_398_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_398_);
lean_dec_ref(v___x_398_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0___boxed(lean_object* v_k_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v_b_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0(v_k_399_, v___y_400_, v___y_401_, v_b_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg(lean_object* v_name_409_, uint8_t v_bi_410_, lean_object* v_type_411_, lean_object* v_k_412_, uint8_t v_kind_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v___f_421_; lean_object* v___y_422_; uint8_t v___y_423_; 
lean_inc(v___y_415_);
lean_inc_ref(v___y_414_);
v___f_421_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_421_, 0, v_k_412_);
lean_closure_set(v___f_421_, 1, v___y_414_);
lean_closure_set(v___f_421_, 2, v___y_415_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_409_, v_bi_410_, v_type_411_, v___f_421_, v_kind_413_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
if (v___y_423_ == 0)
{
struct lean_results_1 _res = {v___y_422_, v___y_423_};
return _res;
}
else
{
uint8_t v_tag_424_; 
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_422_, v_tag_424_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___boxed(lean_object* v_name_425_, lean_object* v_bi_426_, lean_object* v_type_427_, lean_object* v_k_428_, lean_object* v_kind_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
uint8_t v_bi_boxed_437_; uint8_t v_kind_boxed_438_; lean_object* v_res_439_; 
v_bi_boxed_437_ = lean_unbox(v_bi_426_);
v_kind_boxed_438_ = lean_unbox(v_kind_429_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg(v_name_425_, v_bi_boxed_437_, v_type_427_, v_k_428_, v_kind_boxed_438_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(lean_object* v_name_440_, lean_object* v_type_441_, lean_object* v_k_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_){
_start:
{
uint8_t v___x_450_; uint8_t v___x_451_; 
v___x_450_ = 0;
v___x_451_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg(v_name_440_, v___x_450_, v_type_441_, v_k_442_, v___x_451_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg___boxed(lean_object* v_name_454_, lean_object* v_type_455_, lean_object* v_k_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(v_name_454_, v_type_455_, v_k_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
lean_dec(v___y_458_);
lean_dec_ref(v___y_457_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg(lean_object* v_t_465_, lean_object* v_k_466_, lean_object* v_fallback_467_){
_start:
{
if (!lean_is_scalar(v_t_465_))
{
lean_object* v_k_468_; lean_object* v_v_469_; lean_object* v_l_470_; lean_object* v_r_471_; uint8_t v___x_472_; 
v_k_468_ = lean_ctor_get(v_t_465_, 1);
v_v_469_ = lean_ctor_get(v_t_465_, 2);
v_l_470_ = lean_ctor_get(v_t_465_, 3);
v_r_471_ = lean_ctor_get(v_t_465_, 4);
v___x_472_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_466_, v_k_468_);
switch(v___x_472_)
{
case 0:
{
v_t_465_ = v_l_470_;
goto _start;
}
case 1:
{
lean_inc(v_v_469_);
return v_v_469_;
}
case 2:
{
v_t_465_ = v_r_471_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_467_);
return v_fallback_467_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg___boxed(lean_object* v_t_475_, lean_object* v_k_476_, lean_object* v_fallback_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg(v_t_475_, v_k_476_, v_fallback_477_);
lean_dec(v_fallback_477_);
lean_dec(v_k_476_);
lean_dec(v_t_475_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1(lean_object* v_fvarIdToPos_479_, size_t v_sz_480_, size_t v_i_481_, lean_object* v_bs_482_){
_start:
{
uint8_t v___x_483_; 
v___x_483_ = lean_usize_dec_lt(v_i_481_, v_sz_480_);
if (v___x_483_ == 0)
{
return v_bs_482_;
}
else
{
lean_object* v_v_484_; lean_object* v___x_485_; lean_object* v_bs_x27_486_; lean_object* v___x_487_; size_t v___x_488_; size_t v___x_489_; lean_object* v___x_490_; 
v_v_484_ = lean_array_uget(v_bs_482_, v_i_481_);
v___x_485_ = lean_unsigned_to_nat(0u);
v_bs_x27_486_ = lean_array_uset(v_bs_482_, v_i_481_, v___x_485_);
v___x_487_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg(v_fvarIdToPos_479_, v_v_484_, v___x_485_);
lean_dec(v_v_484_);
v___x_488_ = ((size_t)1ULL);
v___x_489_ = lean_usize_add(v_i_481_, v___x_488_);
v___x_490_ = lean_array_uset(v_bs_x27_486_, v_i_481_, v___x_487_);
v_i_481_ = v___x_489_;
v_bs_482_ = v___x_490_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1___boxed(lean_object* v_fvarIdToPos_492_, lean_object* v_sz_493_, lean_object* v_i_494_, lean_object* v_bs_495_){
_start:
{
size_t v_sz_boxed_496_; size_t v_i_boxed_497_; lean_object* v_res_498_; 
v_sz_boxed_496_ = lean_unbox_usize(v_sz_493_);
lean_dec(v_sz_493_);
v_i_boxed_497_ = lean_unbox_usize(v_i_494_);
lean_dec(v_i_494_);
v_res_498_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1(v_fvarIdToPos_492_, v_sz_boxed_496_, v_i_boxed_497_, v_bs_495_);
lean_dec(v_fvarIdToPos_492_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0___boxed(lean_object** _args){
lean_object* v_fvarIdToPos_508_ = _args[0];
lean_object* v_subst_509_ = _args[1];
lean_object* v_sz_510_ = _args[2];
lean_object* v___x_511_ = _args[3];
lean_object* v_fvarIds_512_ = _args[4];
lean_object* v_x_513_ = _args[5];
lean_object* v_xs_514_ = _args[6];
lean_object* v_xs_x27_515_ = _args[7];
lean_object* v_args_516_ = _args[8];
lean_object* v_a_517_ = _args[9];
lean_object* v_types_518_ = _args[10];
lean_object* v_a_519_ = _args[11];
lean_object* v_varDeps_520_ = _args[12];
lean_object* v_varPos_521_ = _args[13];
lean_object* v_haveExpr_522_ = _args[14];
lean_object* v_body_523_ = _args[15];
lean_object* v_x_x27_524_ = _args[16];
lean_object* v___y_525_ = _args[17];
lean_object* v___y_526_ = _args[18];
lean_object* v___y_527_ = _args[19];
lean_object* v___y_528_ = _args[20];
lean_object* v___y_529_ = _args[21];
lean_object* v___y_530_ = _args[22];
lean_object* v___y_531_ = _args[23];
_start:
{
size_t v_sz_boxed_532_; size_t v___x_5700__boxed_533_; lean_object* v_res_534_; 
v_sz_boxed_532_ = lean_unbox_usize(v_sz_510_);
lean_dec(v_sz_510_);
v___x_5700__boxed_533_ = lean_unbox_usize(v___x_511_);
lean_dec(v___x_511_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0(v_fvarIdToPos_508_, v_subst_509_, v_sz_boxed_532_, v___x_5700__boxed_533_, v_fvarIds_512_, v_x_513_, v_xs_514_, v_xs_x27_515_, v_args_516_, v_a_517_, v_types_518_, v_a_519_, v_varDeps_520_, v_varPos_521_, v_haveExpr_522_, v_body_523_, v_x_x27_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
v_res_534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_534_, 0, _res.v0);
}
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
return v_res_534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1(lean_object* v_v_535_, lean_object* v_fvarIdToPos_536_, uint8_t v_nondep_537_, lean_object* v_t_538_, lean_object* v_subst_539_, lean_object* v_xs_540_, lean_object* v_xs_x27_541_, lean_object* v_args_542_, lean_object* v_types_543_, lean_object* v_varDeps_544_, lean_object* v_haveExpr_545_, lean_object* v_body_546_, lean_object* v_declName_547_, lean_object* v_x_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v_fvarIds_556_; size_t v_sz_557_; size_t v___x_558_; lean_object* v_varPos_559_; lean_object* v_ys_560_; uint8_t v___x_561_; uint8_t v___x_562_; lean_object* v___y_563_; uint8_t v___y_564_; 
lean_inc(v_fvarIdToPos_536_);
lean_inc_ref(v_v_535_);
v_fvarIds_556_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_collectFVarIdsAt(v_v_535_, v_fvarIdToPos_536_);
v_sz_557_ = lean_array_size(v_fvarIds_556_);
v___x_558_ = ((size_t)0ULL);
lean_inc_ref_n(v_fvarIds_556_, 2);
v_varPos_559_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__1(v_fvarIdToPos_536_, v_sz_557_, v___x_558_, v_fvarIds_556_);
v_ys_560_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__2(v_sz_557_, v___x_558_, v_fvarIds_556_);
v___x_561_ = 0;
v___x_562_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ys_560_, v_v_535_, v___x_561_, v_nondep_537_, v___x_561_, v_nondep_537_, v___x_562_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
if (v___y_564_ == 0)
{
lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_ys_560_, v_t_538_, v___x_561_, v_nondep_537_, v_nondep_537_, v___x_562_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
lean_dec_ref(v_ys_560_);
if (v___y_566_ == 0)
{
lean_object* v___y_567_; uint8_t v___y_568_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_565_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___f_571_; 
v___x_569_ = lean_box_usize(v_sz_557_);
v___x_570_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed__const__1));
lean_inc(v___y_567_);
v___f_571_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0___boxed), 24, 16);
lean_closure_set(v___f_571_, 0, v_fvarIdToPos_536_);
lean_closure_set(v___f_571_, 1, v_subst_539_);
lean_closure_set(v___f_571_, 2, v___x_569_);
lean_closure_set(v___f_571_, 3, v___x_570_);
lean_closure_set(v___f_571_, 4, v_fvarIds_556_);
lean_closure_set(v___f_571_, 5, v_x_548_);
lean_closure_set(v___f_571_, 6, v_xs_540_);
lean_closure_set(v___f_571_, 7, v_xs_x27_541_);
lean_closure_set(v___f_571_, 8, v_args_542_);
lean_closure_set(v___f_571_, 9, v___y_563_);
lean_closure_set(v___f_571_, 10, v_types_543_);
lean_closure_set(v___f_571_, 11, v___y_567_);
lean_closure_set(v___f_571_, 12, v_varDeps_544_);
lean_closure_set(v___f_571_, 13, v_varPos_559_);
lean_closure_set(v___f_571_, 14, v_haveExpr_545_);
lean_closure_set(v___f_571_, 15, v_body_546_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(v_declName_547_, v___y_567_, v___f_571_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
}
else
{
uint8_t v_tag_574_; 
lean_dec(v___y_563_);
lean_dec_ref(v_varPos_559_);
lean_dec_ref(v_fvarIds_556_);
lean_dec_ref(v_x_548_);
lean_dec(v_declName_547_);
lean_dec_ref(v_body_546_);
lean_dec_ref(v_haveExpr_545_);
lean_dec_ref(v_varDeps_544_);
lean_dec_ref(v_types_543_);
lean_dec_ref(v_args_542_);
lean_dec_ref(v_xs_x27_541_);
lean_dec_ref(v_xs_540_);
lean_dec_ref(v_subst_539_);
lean_dec(v_fvarIdToPos_536_);
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_574_};
return _res;
}
}
else
{
uint8_t v_tag_575_; 
lean_dec(v___y_563_);
lean_dec_ref(v_varPos_559_);
lean_dec_ref(v_fvarIds_556_);
lean_dec_ref(v_x_548_);
lean_dec(v_declName_547_);
lean_dec_ref(v_body_546_);
lean_dec_ref(v_haveExpr_545_);
lean_dec_ref(v_varDeps_544_);
lean_dec_ref(v_types_543_);
lean_dec_ref(v_args_542_);
lean_dec_ref(v_xs_x27_541_);
lean_dec_ref(v_xs_540_);
lean_dec_ref(v_subst_539_);
lean_dec(v_fvarIdToPos_536_);
v_tag_575_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_575_};
return _res;
}
}
else
{
uint8_t v_tag_576_; 
lean_dec_ref(v_ys_560_);
lean_dec_ref(v_varPos_559_);
lean_dec_ref(v_fvarIds_556_);
lean_dec_ref(v_x_548_);
lean_dec(v_declName_547_);
lean_dec_ref(v_body_546_);
lean_dec_ref(v_haveExpr_545_);
lean_dec_ref(v_varDeps_544_);
lean_dec_ref(v_types_543_);
lean_dec_ref(v_args_542_);
lean_dec_ref(v_xs_x27_541_);
lean_dec_ref(v_xs_540_);
lean_dec_ref(v_subst_539_);
lean_dec_ref(v_t_538_);
lean_dec(v_fvarIdToPos_536_);
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_563_, v_tag_576_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed(lean_object** _args){
lean_object* v_v_577_ = _args[0];
lean_object* v_fvarIdToPos_578_ = _args[1];
lean_object* v_nondep_579_ = _args[2];
lean_object* v_t_580_ = _args[3];
lean_object* v_subst_581_ = _args[4];
lean_object* v_xs_582_ = _args[5];
lean_object* v_xs_x27_583_ = _args[6];
lean_object* v_args_584_ = _args[7];
lean_object* v_types_585_ = _args[8];
lean_object* v_varDeps_586_ = _args[9];
lean_object* v_haveExpr_587_ = _args[10];
lean_object* v_body_588_ = _args[11];
lean_object* v_declName_589_ = _args[12];
lean_object* v_x_590_ = _args[13];
lean_object* v___y_591_ = _args[14];
lean_object* v___y_592_ = _args[15];
lean_object* v___y_593_ = _args[16];
lean_object* v___y_594_ = _args[17];
lean_object* v___y_595_ = _args[18];
lean_object* v___y_596_ = _args[19];
lean_object* v___y_597_ = _args[20];
_start:
{
uint8_t v_nondep_5727__boxed_598_; lean_object* v_res_599_; 
v_nondep_5727__boxed_598_ = lean_unbox(v_nondep_579_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1(v_v_577_, v_fvarIdToPos_578_, v_nondep_5727__boxed_598_, v_t_580_, v_subst_581_, v_xs_582_, v_xs_x27_583_, v_args_584_, v_types_585_, v_varDeps_586_, v_haveExpr_587_, v_body_588_, v_declName_589_, v_x_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
lean_dec(v___y_594_);
lean_dec_ref(v___y_593_);
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go(lean_object* v_haveExpr_600_, lean_object* v_e_601_, lean_object* v_xs_602_, lean_object* v_xs_x27_603_, lean_object* v_args_604_, lean_object* v_subst_605_, lean_object* v_types_606_, lean_object* v_varDeps_607_, lean_object* v_fvarIdToPos_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; 
if (lean_ptr_tag(v_e_601_) == 8)
{
uint8_t v_nondep_655_; 
v_nondep_655_ = lean_ctor_get_uint8(v_e_601_, sizeof(void*)*4 + 8);
if (v_nondep_655_ == 1)
{
lean_object* v_declName_656_; lean_object* v_type_657_; lean_object* v_value_658_; lean_object* v_body_659_; lean_object* v_t_660_; lean_object* v_v_661_; lean_object* v___x_662_; lean_object* v___f_663_; 
v_declName_656_ = lean_ctor_get(v_e_601_, 0);
lean_inc_n(v_declName_656_, 2);
v_type_657_ = lean_ctor_get(v_e_601_, 1);
lean_inc_ref(v_type_657_);
v_value_658_ = lean_ctor_get(v_e_601_, 2);
lean_inc_ref(v_value_658_);
v_body_659_ = lean_ctor_get(v_e_601_, 3);
lean_inc_ref(v_body_659_);
lean_dec_ref_known(v_e_601_, 4);
v_t_660_ = lean_expr_instantiate_rev(v_type_657_, v_xs_602_);
lean_dec_ref(v_type_657_);
v_v_661_ = lean_expr_instantiate_rev(v_value_658_, v_xs_602_);
lean_dec_ref(v_value_658_);
v___x_662_ = lean_box(v_nondep_655_);
lean_inc_ref(v_t_660_);
v___f_663_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__1___boxed), 21, 13);
lean_closure_set(v___f_663_, 0, v_v_661_);
lean_closure_set(v___f_663_, 1, v_fvarIdToPos_608_);
lean_closure_set(v___f_663_, 2, v___x_662_);
lean_closure_set(v___f_663_, 3, v_t_660_);
lean_closure_set(v___f_663_, 4, v_subst_605_);
lean_closure_set(v___f_663_, 5, v_xs_602_);
lean_closure_set(v___f_663_, 6, v_xs_x27_603_);
lean_closure_set(v___f_663_, 7, v_args_604_);
lean_closure_set(v___f_663_, 8, v_types_606_);
lean_closure_set(v___f_663_, 9, v_varDeps_607_);
lean_closure_set(v___f_663_, 10, v_haveExpr_600_);
lean_closure_set(v___f_663_, 11, v_body_659_);
lean_closure_set(v___f_663_, 12, v_declName_656_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(v_declName_656_, v_t_660_, v___f_663_, v_a_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_);
}
else
{
lean_dec(v_fvarIdToPos_608_);
lean_dec_ref(v_xs_602_);
v___y_617_ = v_a_609_;
v___y_618_ = v_a_610_;
v___y_619_ = v_a_611_;
v___y_620_ = v_a_612_;
v___y_621_ = v_a_613_;
v___y_622_ = v_a_614_;
goto v___jp_616_;
}
}
else
{
lean_dec(v_fvarIdToPos_608_);
lean_dec_ref(v_xs_602_);
v___y_617_ = v_a_609_;
v___y_618_ = v_a_610_;
v___y_619_ = v_a_611_;
v___y_620_ = v_a_612_;
v___y_621_ = v_a_613_;
v___y_622_ = v_a_614_;
goto v___jp_616_;
}
v___jp_616_:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v___x_623_ = lean_unsigned_to_nat(0u);
v___x_624_ = lean_array_get_size(v_subst_605_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_e_601_, v___x_623_, v___x_624_, v_subst_605_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_627_; uint8_t v___y_628_; 
lean_inc(v___y_625_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___y_625_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
lean_object* v___y_629_; uint8_t v___y_630_; 
lean_inc(v___y_627_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_627_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
lean_object* v___y_631_; uint8_t v___y_632_; 
lean_inc(v___y_627_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_mkArrows(v_types_606_, v___y_627_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_631_ = _res.v0;
v___y_632_ = _res.v1;
}
lean_dec_ref(v_types_606_);
if (v___y_632_ == 0)
{
lean_object* v___y_633_; uint8_t v___y_634_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkLambdaFVarsS(v_xs_x27_603_, v___y_625_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
if (v___y_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___y_636_; uint8_t v___y_637_; 
v___x_635_ = l_Lean_mkAppN(v___y_633_, v_args_604_);
lean_dec_ref(v_args_604_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_635_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v_tag_648_; 
v___x_638_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__1));
v___x_639_ = lean_box(0);
lean_inc(v___y_629_);
v___x_640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_640_, 0, v___y_629_);
lean_ctor_set(v___x_640_, 1, v___x_639_);
lean_inc_ref(v___x_640_);
v___x_641_ = l_Lean_mkConst(v___x_638_, v___x_640_);
lean_inc(v___y_636_);
lean_inc_ref(v_haveExpr_600_);
lean_inc_n(v___y_627_, 2);
v___x_642_ = l_Lean_mkApp3(v___x_641_, v___y_627_, v_haveExpr_600_, v___y_636_);
v___x_643_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3));
v___x_644_ = l_Lean_mkConst(v___x_643_, v___x_640_);
v___x_645_ = l_Lean_mkAppB(v___x_644_, v___y_627_, v_haveExpr_600_);
v___x_646_ = l_Lean_Meta_mkExpectedPropHint(v___x_645_, v___x_642_);
v___x_647_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_647_, 0, v___y_627_);
lean_ctor_set(v___x_647_, 1, v___y_629_);
lean_ctor_set(v___x_647_, 2, v___y_636_);
lean_ctor_set(v___x_647_, 3, v___x_646_);
lean_ctor_set(v___x_647_, 4, v_varDeps_607_);
lean_ctor_set(v___x_647_, 5, v___y_631_);
v_tag_648_ = 0;
struct lean_results_1 _res = {v___x_647_, v_tag_648_};
return _res;
}
else
{
uint8_t v_tag_649_; 
lean_dec(v___y_631_);
lean_dec(v___y_629_);
lean_dec(v___y_627_);
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_haveExpr_600_);
v_tag_649_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_649_};
return _res;
}
}
else
{
uint8_t v_tag_650_; 
lean_dec(v___y_631_);
lean_dec(v___y_629_);
lean_dec(v___y_627_);
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_args_604_);
lean_dec_ref(v_haveExpr_600_);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_633_, v_tag_650_};
return _res;
}
}
else
{
uint8_t v_tag_651_; 
lean_dec(v___y_629_);
lean_dec(v___y_627_);
lean_dec(v___y_625_);
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_args_604_);
lean_dec_ref(v_xs_x27_603_);
lean_dec_ref(v_haveExpr_600_);
v_tag_651_ = 1;
struct lean_results_1 _res = {v___y_631_, v_tag_651_};
return _res;
}
}
else
{
uint8_t v_tag_652_; 
lean_dec(v___y_627_);
lean_dec(v___y_625_);
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_types_606_);
lean_dec_ref(v_args_604_);
lean_dec_ref(v_xs_x27_603_);
lean_dec_ref(v_haveExpr_600_);
v_tag_652_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_652_};
return _res;
}
}
else
{
uint8_t v_tag_653_; 
lean_dec(v___y_625_);
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_types_606_);
lean_dec_ref(v_args_604_);
lean_dec_ref(v_xs_x27_603_);
lean_dec_ref(v_haveExpr_600_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_653_};
return _res;
}
}
else
{
uint8_t v_tag_654_; 
lean_dec_ref(v_varDeps_607_);
lean_dec_ref(v_types_606_);
lean_dec_ref(v_args_604_);
lean_dec_ref(v_xs_x27_603_);
lean_dec_ref(v_haveExpr_600_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_654_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___lam__0(lean_object* v_fvarIdToPos_666_, lean_object* v_subst_667_, size_t v_sz_668_, size_t v___x_669_, lean_object* v_fvarIds_670_, lean_object* v_x_671_, lean_object* v_xs_672_, lean_object* v_xs_x27_673_, lean_object* v_args_674_, lean_object* v_a_675_, lean_object* v_types_676_, lean_object* v_a_677_, lean_object* v_varDeps_678_, lean_object* v_varPos_679_, lean_object* v_haveExpr_680_, lean_object* v_body_681_, lean_object* v_x_x27_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___y_692_; uint8_t v___y_693_; 
v___x_690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__3(v_fvarIdToPos_666_, v_subst_667_, v_sz_668_, v___x_669_, v_fvarIds_670_);
lean_inc_ref(v_x_x27_682_);
v___x_691_ = l_Lean_mkAppN(v_x_x27_682_, v___x_690_);
lean_dec_ref(v___x_690_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_691_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_694_ = l_Lean_Expr_fvarId_x21(v_x_671_);
v___x_695_ = lean_array_get_size(v_xs_672_);
v___x_696_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v___x_694_, v___x_695_, v_fvarIdToPos_666_);
v___x_697_ = lean_array_push(v_xs_672_, v_x_671_);
v___x_698_ = lean_array_push(v_xs_x27_673_, v_x_x27_682_);
v___x_699_ = lean_array_push(v_args_674_, v_a_675_);
v___x_700_ = lean_array_push(v_subst_667_, v___y_692_);
v___x_701_ = lean_array_push(v_types_676_, v_a_677_);
v___x_702_ = lean_array_push(v_varDeps_678_, v_varPos_679_);
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go(v_haveExpr_680_, v_body_681_, v___x_697_, v___x_698_, v___x_699_, v___x_700_, v___x_701_, v___x_702_, v___x_696_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
}
else
{
uint8_t v_tag_705_; 
lean_dec_ref(v_x_x27_682_);
lean_dec_ref(v_body_681_);
lean_dec_ref(v_haveExpr_680_);
lean_dec_ref(v_varPos_679_);
lean_dec_ref(v_varDeps_678_);
lean_dec_ref(v_a_677_);
lean_dec_ref(v_types_676_);
lean_dec_ref(v_a_675_);
lean_dec_ref(v_args_674_);
lean_dec_ref(v_xs_x27_673_);
lean_dec_ref(v_xs_672_);
lean_dec_ref(v_x_671_);
lean_dec_ref(v_subst_667_);
lean_dec(v_fvarIdToPos_666_);
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_705_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___boxed(lean_object* v_haveExpr_706_, lean_object* v_e_707_, lean_object* v_xs_708_, lean_object* v_xs_x27_709_, lean_object* v_args_710_, lean_object* v_subst_711_, lean_object* v_types_712_, lean_object* v_varDeps_713_, lean_object* v_fvarIdToPos_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
lean_object* v_res_722_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go(v_haveExpr_706_, v_e_707_, v_xs_708_, v_xs_x27_709_, v_args_710_, v_subst_711_, v_types_712_, v_varDeps_713_, v_fvarIdToPos_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_);
v_res_722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_722_, 0, _res.v0);
}
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0(lean_object* v_00_u03b4_723_, lean_object* v_t_724_, lean_object* v_k_725_, lean_object* v_fallback_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___redArg(v_t_724_, v_k_725_, v_fallback_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0___boxed(lean_object* v_00_u03b4_728_, lean_object* v_t_729_, lean_object* v_k_730_, lean_object* v_fallback_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__0(v_00_u03b4_728_, v_t_729_, v_k_730_, v_fallback_731_);
lean_dec(v_fallback_731_);
lean_dec(v_k_730_);
lean_dec(v_t_729_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4(lean_object* v_00_u03b1_733_, lean_object* v_name_734_, uint8_t v_bi_735_, lean_object* v_type_736_, lean_object* v_k_737_, uint8_t v_kind_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg(v_name_734_, v_bi_735_, v_type_736_, v_k_737_, v_kind_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___boxed(lean_object* v_00_u03b1_748_, lean_object* v_name_749_, lean_object* v_bi_750_, lean_object* v_type_751_, lean_object* v_k_752_, lean_object* v_kind_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
uint8_t v_bi_boxed_761_; uint8_t v_kind_boxed_762_; lean_object* v_res_763_; 
v_bi_boxed_761_ = lean_unbox(v_bi_750_);
v_kind_boxed_762_ = lean_unbox(v_kind_753_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4(v_00_u03b1_748_, v_name_749_, v_bi_boxed_761_, v_type_751_, v_k_752_, v_kind_boxed_762_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
return v_res_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4(lean_object* v_00_u03b1_764_, lean_object* v_name_765_, lean_object* v_type_766_, lean_object* v_k_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___redArg(v_name_765_, v_type_766_, v_k_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4___boxed(lean_object* v_00_u03b1_777_, lean_object* v_name_778_, lean_object* v_type_779_, lean_object* v_k_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4(v_00_u03b1_777_, v_name_778_, v_type_779_, v_k_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_toBetaApp(lean_object* v_haveExpr_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_toBetaApp___closed__0));
v___x_800_ = lean_box(1);
lean_inc_ref(v_haveExpr_791_);
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go(v_haveExpr_791_, v_haveExpr_791_, v___x_799_, v___x_799_, v___x_799_, v___x_799_, v___x_799_, v___x_799_, v___x_800_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_, v_a_797_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_toBetaApp___boxed(lean_object* v_haveExpr_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_res_811_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_toBetaApp(v_haveExpr_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v_a_809_);
lean_dec_ref(v_a_808_);
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_consumeForallN(lean_object* v_type_812_, lean_object* v_n_813_){
_start:
{
lean_object* v_zero_814_; uint8_t v_isZero_815_; 
v_zero_814_ = lean_unsigned_to_nat(0u);
v_isZero_815_ = lean_nat_dec_eq(v_n_813_, v_zero_814_);
if (v_isZero_815_ == 1)
{
lean_dec(v_n_813_);
return v_type_812_;
}
else
{
lean_object* v_one_816_; lean_object* v_n_817_; lean_object* v___x_818_; 
v_one_816_ = lean_unsigned_to_nat(1u);
v_n_817_ = lean_nat_sub(v_n_813_, v_one_816_);
lean_dec(v_n_813_);
v___x_818_ = l_Lean_Expr_bindingBody_x21(v_type_812_);
lean_dec_ref(v_type_812_);
v_type_812_ = v___x_818_;
v_n_813_ = v_n_817_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___redArg(lean_object* v_idx_820_, lean_object* v___y_821_){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = l_Lean_Expr_bvar___override(v_idx_820_);
v___x_823_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_822_, v___y_821_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0(lean_object* v_idx_824_, uint8_t v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___redArg(v_idx_824_, v___y_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___boxed(lean_object* v_idx_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
uint8_t v___y_13457__boxed_833_; lean_object* v_res_834_; 
v___y_13457__boxed_833_ = lean_unbox(v___y_830_);
v_res_834_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0(v_idx_829_, v___y_13457__boxed_833_, v___y_831_, v___y_832_);
lean_dec_ref(v___y_831_);
return v_res_834_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0(void){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Std_HashMap_instInhabited___redArg();
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1(lean_object* v_msg_836_, uint8_t v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
lean_object* v___x_840_; lean_object* v___f_841_; lean_object* v___f_842_; lean_object* v___f_843_; lean_object* v___x_602__overap_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_840_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___closed__0);
v___f_841_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_841_, 0, v___x_840_);
v___f_842_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_842_, 0, v___f_841_);
v___f_843_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_843_, 0, v___f_842_);
v___x_602__overap_844_ = lean_panic_fn_borrowed(v___f_843_, v_msg_836_);
lean_dec_ref(v___f_843_);
v___x_845_ = lean_box(v___y_837_);
lean_inc_ref(v___y_838_);
v___x_846_ = lean_apply_3(v___x_602__overap_844_, v___x_845_, v___y_838_, v___y_839_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1___boxed(lean_object* v_msg_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
uint8_t v___y_13470__boxed_851_; lean_object* v_res_852_; 
v___y_13470__boxed_851_ = lean_unbox(v___y_848_);
v_res_852_ = l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1(v_msg_847_, v___y_13470__boxed_851_, v___y_849_, v___y_850_);
lean_dec_ref(v___y_849_);
return v_res_852_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0(void){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(lean_object* v_msg_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_1064__overap_863_; lean_object* v___x_864_; 
v___x_862_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___closed__0);
v___x_1064__overap_863_ = lean_panic_fn_borrowed(v___x_862_, v_msg_854_);
lean_inc(v___y_860_);
lean_inc_ref(v___y_859_);
lean_inc(v___y_858_);
lean_inc_ref(v___y_857_);
lean_inc(v___y_856_);
lean_inc_ref(v___y_855_);
v___x_864_ = lean_apply_7(v___x_1064__overap_863_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_864_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_864_);
lean_dec_ref(v___x_864_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3___boxed(lean_object* v_msg_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(v_msg_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
v_res_873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_873_, 0, _res.v0);
}
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(lean_object* v_x_874_, lean_object* v_t_875_, lean_object* v_v_876_, lean_object* v_b_877_, uint8_t v_nondep_878_, lean_object* v___y_879_, uint8_t v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
lean_object* v___y_884_; lean_object* v___y_885_; 
if (v___y_880_ == 0)
{
v___y_884_ = v___y_879_;
v___y_885_ = v___y_882_;
goto v___jp_883_;
}
else
{
lean_object* v___x_907_; 
v___x_907_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_875_, v___y_880_, v___y_881_, v___y_882_);
if (lean_ptr_tag(v___x_907_) == 0)
{
lean_object* v_a_908_; lean_object* v___x_909_; 
v_a_908_ = lean_ctor_get(v___x_907_, 1);
lean_inc(v_a_908_);
lean_dec_ref_known(v___x_907_, 2);
v___x_909_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_876_, v___y_880_, v___y_881_, v_a_908_);
if (lean_ptr_tag(v___x_909_) == 0)
{
lean_object* v_a_910_; lean_object* v___x_911_; 
v_a_910_ = lean_ctor_get(v___x_909_, 1);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_909_, 2);
v___x_911_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_877_, v___y_880_, v___y_881_, v_a_910_);
if (lean_ptr_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; 
v_a_912_ = lean_ctor_get(v___x_911_, 1);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_911_, 2);
v___y_884_ = v___y_879_;
v___y_885_ = v_a_912_;
goto v___jp_883_;
}
else
{
lean_object* v_a_913_; lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_921_; 
lean_dec_ref(v___y_879_);
lean_dec_ref(v_b_877_);
lean_dec_ref(v_v_876_);
lean_dec_ref(v_t_875_);
lean_dec(v_x_874_);
v_a_913_ = lean_ctor_get(v___x_911_, 0);
v_a_914_ = lean_ctor_get(v___x_911_, 1);
v_isSharedCheck_921_ = !lean_is_exclusive(v___x_911_);
if (v_isSharedCheck_921_ == 0)
{
v___x_916_ = v___x_911_;
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_inc(v_a_913_);
lean_dec(v___x_911_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_919_; 
if (v_isShared_917_ == 0)
{
v___x_919_ = v___x_916_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_913_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_a_914_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
else
{
lean_object* v_a_922_; lean_object* v_a_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_930_; 
lean_dec_ref(v___y_879_);
lean_dec_ref(v_b_877_);
lean_dec_ref(v_v_876_);
lean_dec_ref(v_t_875_);
lean_dec(v_x_874_);
v_a_922_ = lean_ctor_get(v___x_909_, 0);
v_a_923_ = lean_ctor_get(v___x_909_, 1);
v_isSharedCheck_930_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_930_ == 0)
{
v___x_925_ = v___x_909_;
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_a_923_);
lean_inc(v_a_922_);
lean_dec(v___x_909_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_928_; 
if (v_isShared_926_ == 0)
{
v___x_928_ = v___x_925_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_a_922_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_a_923_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
}
}
else
{
lean_object* v_a_931_; lean_object* v_a_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_939_; 
lean_dec_ref(v___y_879_);
lean_dec_ref(v_b_877_);
lean_dec_ref(v_v_876_);
lean_dec_ref(v_t_875_);
lean_dec(v_x_874_);
v_a_931_ = lean_ctor_get(v___x_907_, 0);
v_a_932_ = lean_ctor_get(v___x_907_, 1);
v_isSharedCheck_939_ = !lean_is_exclusive(v___x_907_);
if (v_isSharedCheck_939_ == 0)
{
v___x_934_ = v___x_907_;
v_isShared_935_ = v_isSharedCheck_939_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_a_932_);
lean_inc(v_a_931_);
lean_dec(v___x_907_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_939_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_937_; 
if (v_isShared_935_ == 0)
{
v___x_937_ = v___x_934_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_a_931_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v_a_932_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
return v___x_937_;
}
}
}
}
v___jp_883_:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = l_Lean_Expr_letE___override(v_x_874_, v_t_875_, v_v_876_, v_b_877_, v_nondep_878_);
v___x_887_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_886_, v___y_885_);
if (lean_ptr_tag(v___x_887_) == 0)
{
lean_object* v_a_888_; lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_897_; 
v_a_888_ = lean_ctor_get(v___x_887_, 0);
v_a_889_ = lean_ctor_get(v___x_887_, 1);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_897_ == 0)
{
v___x_891_ = v___x_887_;
v_isShared_892_ = v_isSharedCheck_897_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_inc(v_a_888_);
lean_dec(v___x_887_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_897_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_893_, 0, v_a_888_);
lean_ctor_set(v___x_893_, 1, v___y_884_);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 0, v___x_893_);
v___x_895_ = v___x_891_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_893_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_a_889_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
else
{
lean_object* v_a_898_; lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
lean_dec_ref(v___y_884_);
v_a_898_ = lean_ctor_get(v___x_887_, 0);
v_a_899_ = lean_ctor_get(v___x_887_, 1);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_887_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_inc(v_a_898_);
lean_dec(v___x_887_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_898_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_a_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6___boxed(lean_object* v_x_940_, lean_object* v_t_941_, lean_object* v_v_942_, lean_object* v_b_943_, lean_object* v_nondep_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
uint8_t v_nondep_boxed_949_; uint8_t v___y_13521__boxed_950_; lean_object* v_res_951_; 
v_nondep_boxed_949_ = lean_unbox(v_nondep_944_);
v___y_13521__boxed_950_ = lean_unbox(v___y_946_);
v_res_951_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(v_x_940_, v_t_941_, v_v_942_, v_b_943_, v_nondep_boxed_949_, v___y_945_, v___y_13521__boxed_950_, v___y_947_, v___y_948_);
lean_dec_ref(v___y_947_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4(lean_object* v_x_952_, uint8_t v_bi_953_, lean_object* v_t_954_, lean_object* v_b_955_, lean_object* v___y_956_, uint8_t v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v___y_961_; lean_object* v___y_962_; 
if (v___y_957_ == 0)
{
v___y_961_ = v___y_956_;
v___y_962_ = v___y_959_;
goto v___jp_960_;
}
else
{
lean_object* v___x_984_; 
v___x_984_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_954_, v___y_957_, v___y_958_, v___y_959_);
if (lean_ptr_tag(v___x_984_) == 0)
{
lean_object* v_a_985_; lean_object* v___x_986_; 
v_a_985_ = lean_ctor_get(v___x_984_, 1);
lean_inc(v_a_985_);
lean_dec_ref_known(v___x_984_, 2);
v___x_986_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_955_, v___y_957_, v___y_958_, v_a_985_);
if (lean_ptr_tag(v___x_986_) == 0)
{
lean_object* v_a_987_; 
v_a_987_ = lean_ctor_get(v___x_986_, 1);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_986_, 2);
v___y_961_ = v___y_956_;
v___y_962_ = v_a_987_;
goto v___jp_960_;
}
else
{
lean_object* v_a_988_; lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_996_; 
lean_dec_ref(v___y_956_);
lean_dec_ref(v_b_955_);
lean_dec_ref(v_t_954_);
lean_dec(v_x_952_);
v_a_988_ = lean_ctor_get(v___x_986_, 0);
v_a_989_ = lean_ctor_get(v___x_986_, 1);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_996_ == 0)
{
v___x_991_ = v___x_986_;
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_inc(v_a_988_);
lean_dec(v___x_986_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_a_988_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_a_989_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
else
{
lean_object* v_a_997_; lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1005_; 
lean_dec_ref(v___y_956_);
lean_dec_ref(v_b_955_);
lean_dec_ref(v_t_954_);
lean_dec(v_x_952_);
v_a_997_ = lean_ctor_get(v___x_984_, 0);
v_a_998_ = lean_ctor_get(v___x_984_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_984_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_1000_ = v___x_984_;
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_inc(v_a_997_);
lean_dec(v___x_984_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1003_; 
if (v_isShared_1001_ == 0)
{
v___x_1003_ = v___x_1000_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_a_997_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_a_998_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
v___jp_960_:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = l_Lean_Expr_lam___override(v_x_952_, v_t_954_, v_b_955_, v_bi_953_);
v___x_964_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_963_, v___y_962_);
if (lean_ptr_tag(v___x_964_) == 0)
{
lean_object* v_a_965_; lean_object* v_a_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_974_; 
v_a_965_ = lean_ctor_get(v___x_964_, 0);
v_a_966_ = lean_ctor_get(v___x_964_, 1);
v_isSharedCheck_974_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_974_ == 0)
{
v___x_968_ = v___x_964_;
v_isShared_969_ = v_isSharedCheck_974_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_a_966_);
lean_inc(v_a_965_);
lean_dec(v___x_964_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_974_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v___x_970_; lean_object* v___x_972_; 
v___x_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_970_, 0, v_a_965_);
lean_ctor_set(v___x_970_, 1, v___y_961_);
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 0, v___x_970_);
v___x_972_ = v___x_968_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_970_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_a_966_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
else
{
lean_object* v_a_975_; lean_object* v_a_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_983_; 
lean_dec_ref(v___y_961_);
v_a_975_ = lean_ctor_get(v___x_964_, 0);
v_a_976_ = lean_ctor_get(v___x_964_, 1);
v_isSharedCheck_983_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_983_ == 0)
{
v___x_978_ = v___x_964_;
v_isShared_979_ = v_isSharedCheck_983_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_a_976_);
lean_inc(v_a_975_);
lean_dec(v___x_964_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_983_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_981_; 
if (v_isShared_979_ == 0)
{
v___x_981_ = v___x_978_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v_a_975_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v_a_976_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4___boxed(lean_object* v_x_1006_, lean_object* v_bi_1007_, lean_object* v_t_1008_, lean_object* v_b_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
uint8_t v_bi_boxed_1014_; uint8_t v___y_13650__boxed_1015_; lean_object* v_res_1016_; 
v_bi_boxed_1014_ = lean_unbox(v_bi_1007_);
v___y_13650__boxed_1015_ = lean_unbox(v___y_1011_);
v_res_1016_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4(v_x_1006_, v_bi_boxed_1014_, v_t_1008_, v_b_1009_, v___y_1010_, v___y_13650__boxed_1015_, v___y_1012_, v___y_1013_);
lean_dec_ref(v___y_1012_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5(lean_object* v_x_1017_, uint8_t v_bi_1018_, lean_object* v_t_1019_, lean_object* v_b_1020_, lean_object* v___y_1021_, uint8_t v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___y_1026_; lean_object* v___y_1027_; 
if (v___y_1022_ == 0)
{
v___y_1026_ = v___y_1021_;
v___y_1027_ = v___y_1024_;
goto v___jp_1025_;
}
else
{
lean_object* v___x_1049_; 
v___x_1049_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1019_, v___y_1022_, v___y_1023_, v___y_1024_);
if (lean_ptr_tag(v___x_1049_) == 0)
{
lean_object* v_a_1050_; lean_object* v___x_1051_; 
v_a_1050_ = lean_ctor_get(v___x_1049_, 1);
lean_inc(v_a_1050_);
lean_dec_ref_known(v___x_1049_, 2);
v___x_1051_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1020_, v___y_1022_, v___y_1023_, v_a_1050_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; 
v_a_1052_ = lean_ctor_get(v___x_1051_, 1);
lean_inc(v_a_1052_);
lean_dec_ref_known(v___x_1051_, 2);
v___y_1026_ = v___y_1021_;
v___y_1027_ = v_a_1052_;
goto v___jp_1025_;
}
else
{
lean_object* v_a_1053_; lean_object* v_a_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1061_; 
lean_dec_ref(v___y_1021_);
lean_dec_ref(v_b_1020_);
lean_dec_ref(v_t_1019_);
lean_dec(v_x_1017_);
v_a_1053_ = lean_ctor_get(v___x_1051_, 0);
v_a_1054_ = lean_ctor_get(v___x_1051_, 1);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1056_ = v___x_1051_;
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_a_1054_);
lean_inc(v_a_1053_);
lean_dec(v___x_1051_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1061_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_a_1053_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_a_1054_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
}
}
else
{
lean_object* v_a_1062_; lean_object* v_a_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1070_; 
lean_dec_ref(v___y_1021_);
lean_dec_ref(v_b_1020_);
lean_dec_ref(v_t_1019_);
lean_dec(v_x_1017_);
v_a_1062_ = lean_ctor_get(v___x_1049_, 0);
v_a_1063_ = lean_ctor_get(v___x_1049_, 1);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1065_ = v___x_1049_;
v_isShared_1066_ = v_isSharedCheck_1070_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_a_1063_);
lean_inc(v_a_1062_);
lean_dec(v___x_1049_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1070_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v___x_1068_; 
if (v_isShared_1066_ == 0)
{
v___x_1068_ = v___x_1065_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_a_1062_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_a_1063_);
v___x_1068_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
return v___x_1068_;
}
}
}
}
v___jp_1025_:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1028_ = l_Lean_Expr_forallE___override(v_x_1017_, v_t_1019_, v_b_1020_, v_bi_1018_);
v___x_1029_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1028_, v___y_1027_);
if (lean_ptr_tag(v___x_1029_) == 0)
{
lean_object* v_a_1030_; lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1039_; 
v_a_1030_ = lean_ctor_get(v___x_1029_, 0);
v_a_1031_ = lean_ctor_get(v___x_1029_, 1);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1033_ = v___x_1029_;
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_inc(v_a_1030_);
lean_dec(v___x_1029_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_a_1030_);
lean_ctor_set(v___x_1035_, 1, v___y_1026_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 0, v___x_1035_);
v___x_1037_ = v___x_1033_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_a_1031_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
else
{
lean_object* v_a_1040_; lean_object* v_a_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1048_; 
lean_dec_ref(v___y_1026_);
v_a_1040_ = lean_ctor_get(v___x_1029_, 0);
v_a_1041_ = lean_ctor_get(v___x_1029_, 1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1043_ = v___x_1029_;
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_a_1041_);
lean_inc(v_a_1040_);
lean_dec(v___x_1029_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1048_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1046_; 
if (v_isShared_1044_ == 0)
{
v___x_1046_ = v___x_1043_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_a_1040_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_a_1041_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5___boxed(lean_object* v_x_1071_, lean_object* v_bi_1072_, lean_object* v_t_1073_, lean_object* v_b_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
uint8_t v_bi_boxed_1079_; uint8_t v___y_13756__boxed_1080_; lean_object* v_res_1081_; 
v_bi_boxed_1079_ = lean_unbox(v_bi_1072_);
v___y_13756__boxed_1080_ = lean_unbox(v___y_1076_);
v_res_1081_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5(v_x_1071_, v_bi_boxed_1079_, v_t_1073_, v_b_1074_, v___y_1075_, v___y_13756__boxed_1080_, v___y_1077_, v___y_1078_);
lean_dec_ref(v___y_1077_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3(lean_object* v_f_1082_, lean_object* v_a_1083_, lean_object* v___y_1084_, uint8_t v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v___y_1089_; lean_object* v___y_1090_; 
if (v___y_1085_ == 0)
{
v___y_1089_ = v___y_1084_;
v___y_1090_ = v___y_1087_;
goto v___jp_1088_;
}
else
{
lean_object* v___x_1112_; 
v___x_1112_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_1082_, v___y_1085_, v___y_1086_, v___y_1087_);
if (lean_ptr_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1114_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 1);
lean_inc(v_a_1113_);
lean_dec_ref_known(v___x_1112_, 2);
v___x_1114_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_1083_, v___y_1085_, v___y_1086_, v_a_1113_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 1);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 2);
v___y_1089_ = v___y_1084_;
v___y_1090_ = v_a_1115_;
goto v___jp_1088_;
}
else
{
lean_object* v_a_1116_; lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1124_; 
lean_dec_ref(v___y_1084_);
lean_dec_ref(v_a_1083_);
lean_dec_ref(v_f_1082_);
v_a_1116_ = lean_ctor_get(v___x_1114_, 0);
v_a_1117_ = lean_ctor_get(v___x_1114_, 1);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1119_ = v___x_1114_;
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_inc(v_a_1116_);
lean_dec(v___x_1114_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1122_; 
if (v_isShared_1120_ == 0)
{
v___x_1122_ = v___x_1119_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_a_1116_);
lean_ctor_set(v_reuseFailAlloc_1123_, 1, v_a_1117_);
v___x_1122_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
return v___x_1122_;
}
}
}
}
else
{
lean_object* v_a_1125_; lean_object* v_a_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
lean_dec_ref(v___y_1084_);
lean_dec_ref(v_a_1083_);
lean_dec_ref(v_f_1082_);
v_a_1125_ = lean_ctor_get(v___x_1112_, 0);
v_a_1126_ = lean_ctor_get(v___x_1112_, 1);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1128_ = v___x_1112_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_a_1126_);
lean_inc(v_a_1125_);
lean_dec(v___x_1112_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_a_1125_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_a_1126_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
v___jp_1088_:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = l_Lean_Expr_app___override(v_f_1082_, v_a_1083_);
v___x_1092_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1091_, v___y_1090_);
if (lean_ptr_tag(v___x_1092_) == 0)
{
lean_object* v_a_1093_; lean_object* v_a_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1102_; 
v_a_1093_ = lean_ctor_get(v___x_1092_, 0);
v_a_1094_ = lean_ctor_get(v___x_1092_, 1);
v_isSharedCheck_1102_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1096_ = v___x_1092_;
v_isShared_1097_ = v_isSharedCheck_1102_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_a_1094_);
lean_inc(v_a_1093_);
lean_dec(v___x_1092_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1102_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1098_; lean_object* v___x_1100_; 
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v_a_1093_);
lean_ctor_set(v___x_1098_, 1, v___y_1089_);
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 0, v___x_1098_);
v___x_1100_ = v___x_1096_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1098_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_a_1094_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
else
{
lean_object* v_a_1103_; lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1111_; 
lean_dec_ref(v___y_1089_);
v_a_1103_ = lean_ctor_get(v___x_1092_, 0);
v_a_1104_ = lean_ctor_get(v___x_1092_, 1);
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1106_ = v___x_1092_;
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_inc(v_a_1103_);
lean_dec(v___x_1092_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1111_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1109_; 
if (v_isShared_1107_ == 0)
{
v___x_1109_ = v___x_1106_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v_a_1103_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v_a_1104_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3___boxed(lean_object* v_f_1134_, lean_object* v_a_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
uint8_t v___y_13862__boxed_1140_; lean_object* v_res_1141_; 
v___y_13862__boxed_1140_ = lean_unbox(v___y_1137_);
v_res_1141_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3(v_f_1134_, v_a_1135_, v___y_1136_, v___y_13862__boxed_1140_, v___y_1138_, v___y_1139_);
lean_dec_ref(v___y_1138_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7(lean_object* v_d_1142_, lean_object* v_e_1143_, lean_object* v___y_1144_, uint8_t v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v___y_1149_; lean_object* v___y_1150_; 
if (v___y_1145_ == 0)
{
v___y_1149_ = v___y_1144_;
v___y_1150_ = v___y_1147_;
goto v___jp_1148_;
}
else
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_1143_, v___y_1145_, v___y_1146_, v___y_1147_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 1);
lean_inc(v_a_1173_);
lean_dec_ref_known(v___x_1172_, 2);
v___y_1149_ = v___y_1144_;
v___y_1150_ = v_a_1173_;
goto v___jp_1148_;
}
else
{
lean_object* v_a_1174_; lean_object* v_a_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1182_; 
lean_dec_ref(v___y_1144_);
lean_dec_ref(v_e_1143_);
lean_dec(v_d_1142_);
v_a_1174_ = lean_ctor_get(v___x_1172_, 0);
v_a_1175_ = lean_ctor_get(v___x_1172_, 1);
v_isSharedCheck_1182_ = !lean_is_exclusive(v___x_1172_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1177_ = v___x_1172_;
v_isShared_1178_ = v_isSharedCheck_1182_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_a_1175_);
lean_inc(v_a_1174_);
lean_dec(v___x_1172_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1182_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1180_; 
if (v_isShared_1178_ == 0)
{
v___x_1180_ = v___x_1177_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v_a_1174_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v_a_1175_);
v___x_1180_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
return v___x_1180_;
}
}
}
}
v___jp_1148_:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = l_Lean_Expr_mdata___override(v_d_1142_, v_e_1143_);
v___x_1152_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1151_, v___y_1150_);
if (lean_ptr_tag(v___x_1152_) == 0)
{
lean_object* v_a_1153_; lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1162_; 
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
v_a_1154_ = lean_ctor_get(v___x_1152_, 1);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1156_ = v___x_1152_;
v_isShared_1157_ = v_isSharedCheck_1162_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_inc(v_a_1153_);
lean_dec(v___x_1152_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1162_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; lean_object* v___x_1160_; 
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v_a_1153_);
lean_ctor_set(v___x_1158_, 1, v___y_1149_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 0, v___x_1158_);
v___x_1160_ = v___x_1156_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1161_, 1, v_a_1154_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
else
{
lean_object* v_a_1163_; lean_object* v_a_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
lean_dec_ref(v___y_1149_);
v_a_1163_ = lean_ctor_get(v___x_1152_, 0);
v_a_1164_ = lean_ctor_get(v___x_1152_, 1);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v___x_1152_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_a_1164_);
lean_inc(v_a_1163_);
lean_dec(v___x_1152_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_a_1163_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_a_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7___boxed(lean_object* v_d_1183_, lean_object* v_e_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
uint8_t v___y_13968__boxed_1189_; lean_object* v_res_1190_; 
v___y_13968__boxed_1189_ = lean_unbox(v___y_1186_);
v_res_1190_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7(v_d_1183_, v_e_1184_, v___y_1185_, v___y_13968__boxed_1189_, v___y_1187_, v___y_1188_);
lean_dec_ref(v___y_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9(lean_object* v_msg_1198_, lean_object* v___y_1199_, uint8_t v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v___f_1203_; lean_object* v___f_1204_; lean_object* v___f_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___f_1215_; lean_object* v___f_1216_; lean_object* v___f_1217_; lean_object* v___f_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_12980__overap_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___f_1203_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__0));
v___f_1204_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__1));
v___f_1205_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__2));
v___x_1206_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__3));
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
lean_ctor_set(v___x_1207_, 1, v___f_1203_);
v___x_1208_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__4));
v___x_1209_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__5));
v___x_1210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1207_);
lean_ctor_set(v___x_1210_, 1, v___x_1208_);
lean_ctor_set(v___x_1210_, 2, v___f_1204_);
lean_ctor_set(v___x_1210_, 3, v___f_1205_);
lean_ctor_set(v___x_1210_, 4, v___x_1209_);
v___x_1211_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___closed__6));
v___x_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1212_, 0, v___x_1210_);
lean_ctor_set(v___x_1212_, 1, v___x_1211_);
v___x_1213_ = l_ReaderT_instMonad___redArg(v___x_1212_);
v___x_1214_ = l_ReaderT_instMonad___redArg(v___x_1213_);
lean_inc_ref_n(v___x_1214_, 6);
v___f_1215_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1215_, 0, v___x_1214_);
v___f_1216_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1216_, 0, v___x_1214_);
v___f_1217_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1217_, 0, v___x_1214_);
v___f_1218_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1218_, 0, v___x_1214_);
v___x_1219_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1219_, 0, lean_box(0));
lean_closure_set(v___x_1219_, 1, lean_box(0));
lean_closure_set(v___x_1219_, 2, v___x_1214_);
v___x_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
lean_ctor_set(v___x_1220_, 1, v___f_1215_);
v___x_1221_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1221_, 0, lean_box(0));
lean_closure_set(v___x_1221_, 1, lean_box(0));
lean_closure_set(v___x_1221_, 2, v___x_1214_);
v___x_1222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1222_, 0, v___x_1220_);
lean_ctor_set(v___x_1222_, 1, v___x_1221_);
lean_ctor_set(v___x_1222_, 2, v___f_1216_);
lean_ctor_set(v___x_1222_, 3, v___f_1217_);
lean_ctor_set(v___x_1222_, 4, v___f_1218_);
v___x_1223_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1223_, 0, lean_box(0));
lean_closure_set(v___x_1223_, 1, lean_box(0));
lean_closure_set(v___x_1223_, 2, v___x_1214_);
v___x_1224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1222_);
lean_ctor_set(v___x_1224_, 1, v___x_1223_);
v___x_1225_ = l_Lean_instInhabitedExpr;
v___x_1226_ = l_instInhabitedOfMonad___redArg(v___x_1224_, v___x_1225_);
v___x_12980__overap_1227_ = lean_panic_fn_borrowed(v___x_1226_, v_msg_1198_);
lean_dec(v___x_1226_);
v___x_1228_ = lean_box(v___y_1200_);
lean_inc_ref(v___y_1201_);
v___x_1229_ = lean_apply_4(v___x_12980__overap_1227_, v___y_1199_, v___x_1228_, v___y_1201_, v___y_1202_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9___boxed(lean_object* v_msg_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
uint8_t v___y_14065__boxed_1235_; lean_object* v_res_1236_; 
v___y_14065__boxed_1235_ = lean_unbox(v___y_1232_);
v_res_1236_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9(v_msg_1230_, v___y_1231_, v___y_14065__boxed_1235_, v___y_1233_, v___y_1234_);
lean_dec_ref(v___y_1233_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8(lean_object* v_structName_1237_, lean_object* v_idx_1238_, lean_object* v_struct_1239_, lean_object* v___y_1240_, uint8_t v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v___y_1245_; lean_object* v___y_1246_; 
if (v___y_1241_ == 0)
{
v___y_1245_ = v___y_1240_;
v___y_1246_ = v___y_1243_;
goto v___jp_1244_;
}
else
{
lean_object* v___x_1268_; 
v___x_1268_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_1239_, v___y_1241_, v___y_1242_, v___y_1243_);
if (lean_ptr_tag(v___x_1268_) == 0)
{
lean_object* v_a_1269_; 
v_a_1269_ = lean_ctor_get(v___x_1268_, 1);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___x_1268_, 2);
v___y_1245_ = v___y_1240_;
v___y_1246_ = v_a_1269_;
goto v___jp_1244_;
}
else
{
lean_object* v_a_1270_; lean_object* v_a_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1278_; 
lean_dec_ref(v___y_1240_);
lean_dec_ref(v_struct_1239_);
lean_dec(v_idx_1238_);
lean_dec(v_structName_1237_);
v_a_1270_ = lean_ctor_get(v___x_1268_, 0);
v_a_1271_ = lean_ctor_get(v___x_1268_, 1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1273_ = v___x_1268_;
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_a_1271_);
lean_inc(v_a_1270_);
lean_dec(v___x_1268_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1276_; 
if (v_isShared_1274_ == 0)
{
v___x_1276_ = v___x_1273_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_a_1270_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_a_1271_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
}
}
v___jp_1244_:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = l_Lean_Expr_proj___override(v_structName_1237_, v_idx_1238_, v_struct_1239_);
v___x_1248_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1247_, v___y_1246_);
if (lean_ptr_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1258_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
v_a_1250_ = lean_ctor_get(v___x_1248_, 1);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1252_ = v___x_1248_;
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_inc(v_a_1249_);
lean_dec(v___x_1248_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1256_; 
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_a_1249_);
lean_ctor_set(v___x_1254_, 1, v___y_1245_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v___x_1254_);
v___x_1256_ = v___x_1252_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_a_1250_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
else
{
lean_object* v_a_1259_; lean_object* v_a_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1267_; 
lean_dec_ref(v___y_1245_);
v_a_1259_ = lean_ctor_get(v___x_1248_, 0);
v_a_1260_ = lean_ctor_get(v___x_1248_, 1);
v_isSharedCheck_1267_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1262_ = v___x_1248_;
v_isShared_1263_ = v_isSharedCheck_1267_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_a_1260_);
lean_inc(v_a_1259_);
lean_dec(v___x_1248_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1267_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1265_; 
if (v_isShared_1263_ == 0)
{
v___x_1265_ = v___x_1262_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_a_1259_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v_a_1260_);
v___x_1265_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
return v___x_1265_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8___boxed(lean_object* v_structName_1279_, lean_object* v_idx_1280_, lean_object* v_struct_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
uint8_t v___y_14136__boxed_1286_; lean_object* v_res_1287_; 
v___y_14136__boxed_1286_ = lean_unbox(v___y_1283_);
v_res_1287_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8(v_structName_1279_, v_idx_1280_, v_struct_1281_, v___y_1282_, v___y_14136__boxed_1286_, v___y_1284_, v___y_1285_);
lean_dec_ref(v___y_1284_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg(lean_object* v_a_1288_, lean_object* v_x_1289_){
_start:
{
if (!lean_is_scalar(v_x_1289_))
{
lean_object* v_key_1291_; lean_object* v_value_1292_; lean_object* v_tail_1293_; lean_object* v_fst_1294_; lean_object* v_snd_1295_; lean_object* v_fst_1296_; lean_object* v_snd_1297_; size_t v___x_1298_; size_t v___x_1299_; uint8_t v___x_1300_; 
v_key_1291_ = lean_ctor_get(v_x_1289_, 0);
v_value_1292_ = lean_ctor_get(v_x_1289_, 1);
v_tail_1293_ = lean_ctor_get(v_x_1289_, 2);
v_fst_1294_ = lean_ctor_get(v_key_1291_, 0);
v_snd_1295_ = lean_ctor_get(v_key_1291_, 1);
v_fst_1296_ = lean_ctor_get(v_a_1288_, 0);
v_snd_1297_ = lean_ctor_get(v_a_1288_, 1);
v___x_1298_ = lean_ptr_addr(v_fst_1294_);
v___x_1299_ = lean_ptr_addr(v_fst_1296_);
v___x_1300_ = lean_usize_dec_eq(v___x_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
v_x_1289_ = v_tail_1293_;
goto _start;
}
else
{
uint8_t v___x_1302_; 
v___x_1302_ = lean_nat_dec_eq(v_snd_1295_, v_snd_1297_);
if (v___x_1302_ == 0)
{
v_x_1289_ = v_tail_1293_;
goto _start;
}
else
{
lean_object* v___x_1304_; 
lean_inc(v_value_1292_);
v___x_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1304_, 0, v_value_1292_);
return v___x_1304_;
}
}
}
else
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_box(0);
return v___x_1290_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg___boxed(lean_object* v_a_1305_, lean_object* v_x_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg(v_a_1305_, v_x_1306_);
lean_dec(v_x_1306_);
lean_dec_ref(v_a_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg(lean_object* v_m_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v_buckets_1310_; lean_object* v_fst_1311_; lean_object* v_snd_1312_; lean_object* v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; uint64_t v___x_1317_; uint64_t v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v_fold_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; size_t v___x_1328_; size_t v___x_1329_; size_t v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v_buckets_1310_ = lean_ctor_get(v_m_1308_, 1);
v_fst_1311_ = lean_ctor_get(v_a_1309_, 0);
v_snd_1312_ = lean_ctor_get(v_a_1309_, 1);
v___x_1313_ = lean_array_get_size(v_buckets_1310_);
v___x_1314_ = lean_ptr_addr(v_fst_1311_);
v___x_1315_ = ((size_t)3ULL);
v___x_1316_ = lean_usize_shift_right(v___x_1314_, v___x_1315_);
v___x_1317_ = lean_usize_to_uint64(v___x_1316_);
v___x_1318_ = lean_uint64_of_nat(v_snd_1312_);
v___x_1319_ = lean_uint64_mix_hash(v___x_1317_, v___x_1318_);
v___x_1320_ = 32ULL;
v___x_1321_ = lean_uint64_shift_right(v___x_1319_, v___x_1320_);
v_fold_1322_ = lean_uint64_xor(v___x_1319_, v___x_1321_);
v___x_1323_ = 16ULL;
v___x_1324_ = lean_uint64_shift_right(v_fold_1322_, v___x_1323_);
v___x_1325_ = lean_uint64_xor(v_fold_1322_, v___x_1324_);
v___x_1326_ = lean_uint64_to_usize(v___x_1325_);
v___x_1327_ = lean_usize_of_nat(v___x_1313_);
v___x_1328_ = ((size_t)1ULL);
v___x_1329_ = lean_usize_sub(v___x_1327_, v___x_1328_);
v___x_1330_ = lean_usize_land(v___x_1326_, v___x_1329_);
v___x_1331_ = lean_array_uget_borrowed(v_buckets_1310_, v___x_1330_);
v___x_1332_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg(v_a_1309_, v___x_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg___boxed(lean_object* v_m_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg(v_m_1333_, v_a_1334_);
lean_dec_ref(v_a_1334_);
lean_dec_ref(v_m_1333_);
return v_res_1335_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Array_instInhabited___redArg();
return v___x_1336_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4(void){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1340_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__3));
v___x_1341_ = lean_unsigned_to_nat(12u);
v___x_1342_ = lean_unsigned_to_nat(234u);
v___x_1343_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__2));
v___x_1344_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1));
v___x_1345_ = l_mkPanicMessageWithDecl(v___x_1344_, v___x_1343_, v___x_1342_, v___x_1341_, v___x_1340_);
return v___x_1345_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1349_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2));
v___x_1350_ = lean_unsigned_to_nat(67u);
v___x_1351_ = lean_unsigned_to_nat(35u);
v___x_1352_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__1));
v___x_1353_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__0));
v___x_1354_ = l_mkPanicMessageWithDecl(v___x_1353_, v___x_1352_, v___x_1351_, v___x_1350_, v___x_1349_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2(lean_object* v_n_1355_, lean_object* v_varDeps_1356_, lean_object* v_xs_1357_, lean_object* v_e_1358_, lean_object* v_offset_1359_, lean_object* v_a_1360_, uint8_t v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
switch(lean_ptr_tag(v_e_1358_))
{
case 5:
{
lean_object* v_fn_1364_; lean_object* v_arg_1365_; lean_object* v___x_1366_; 
v_fn_1364_ = lean_ctor_get(v_e_1358_, 0);
v_arg_1365_ = lean_ctor_get(v_e_1358_, 1);
lean_inc(v_offset_1359_);
lean_inc_ref(v_fn_1364_);
v___x_1366_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_fn_1364_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v_a_1368_; lean_object* v_fst_1369_; lean_object* v_snd_1370_; lean_object* v___x_1371_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1367_);
v_a_1368_ = lean_ctor_get(v___x_1366_, 1);
lean_inc(v_a_1368_);
lean_dec_ref_known(v___x_1366_, 2);
v_fst_1369_ = lean_ctor_get(v_a_1367_, 0);
lean_inc(v_fst_1369_);
v_snd_1370_ = lean_ctor_get(v_a_1367_, 1);
lean_inc(v_snd_1370_);
lean_dec(v_a_1367_);
lean_inc_ref(v_arg_1365_);
v___x_1371_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_arg_1365_, v_offset_1359_, v_snd_1370_, v_a_1361_, v_a_1362_, v_a_1368_);
if (lean_ptr_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1397_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_a_1373_ = lean_ctor_get(v___x_1371_, 1);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1375_ = v___x_1371_;
v_isShared_1376_ = v_isSharedCheck_1397_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1397_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v_fst_1377_; lean_object* v_snd_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1396_; 
v_fst_1377_ = lean_ctor_get(v_a_1372_, 0);
v_snd_1378_ = lean_ctor_get(v_a_1372_, 1);
v_isSharedCheck_1396_ = !lean_is_exclusive(v_a_1372_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1380_ = v_a_1372_;
v_isShared_1381_ = v_isSharedCheck_1396_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_snd_1378_);
lean_inc(v_fst_1377_);
lean_dec(v_a_1372_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1396_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
size_t v___x_1382_; size_t v___x_1383_; uint8_t v___x_1384_; 
v___x_1382_ = lean_ptr_addr(v_fn_1364_);
v___x_1383_ = lean_ptr_addr(v_fst_1369_);
v___x_1384_ = lean_usize_dec_eq(v___x_1382_, v___x_1383_);
if (v___x_1384_ == 0)
{
lean_object* v___x_1385_; 
lean_del_object(v___x_1380_);
lean_del_object(v___x_1375_);
lean_dec_ref_known(v_e_1358_, 2);
v___x_1385_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3(v_fst_1369_, v_fst_1377_, v_snd_1378_, v_a_1361_, v_a_1362_, v_a_1373_);
return v___x_1385_;
}
else
{
size_t v___x_1386_; size_t v___x_1387_; uint8_t v___x_1388_; 
v___x_1386_ = lean_ptr_addr(v_arg_1365_);
v___x_1387_ = lean_ptr_addr(v_fst_1377_);
v___x_1388_ = lean_usize_dec_eq(v___x_1386_, v___x_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; 
lean_del_object(v___x_1380_);
lean_del_object(v___x_1375_);
lean_dec_ref_known(v_e_1358_, 2);
v___x_1389_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__3(v_fst_1369_, v_fst_1377_, v_snd_1378_, v_a_1361_, v_a_1362_, v_a_1373_);
return v___x_1389_;
}
else
{
lean_object* v___x_1391_; 
lean_dec(v_fst_1377_);
lean_dec(v_fst_1369_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 0, v_e_1358_);
v___x_1391_ = v___x_1380_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v_snd_1378_);
v___x_1391_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1393_; 
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 0, v___x_1391_);
v___x_1393_ = v___x_1375_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1394_, 1, v_a_1373_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1369_);
lean_dec_ref_known(v_e_1358_, 2);
return v___x_1371_;
}
}
else
{
lean_dec_ref_known(v_e_1358_, 2);
lean_dec(v_offset_1359_);
return v___x_1366_;
}
}
case 6:
{
lean_object* v_binderName_1398_; lean_object* v_binderType_1399_; lean_object* v_body_1400_; uint8_t v_binderInfo_1401_; lean_object* v___x_1402_; 
v_binderName_1398_ = lean_ctor_get(v_e_1358_, 0);
v_binderType_1399_ = lean_ctor_get(v_e_1358_, 1);
v_body_1400_ = lean_ctor_get(v_e_1358_, 2);
v_binderInfo_1401_ = lean_ctor_get_uint8(v_e_1358_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1359_);
lean_inc_ref(v_binderType_1399_);
v___x_1402_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_binderType_1399_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v_a_1404_; lean_object* v_fst_1405_; lean_object* v_snd_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
lean_inc(v_a_1403_);
v_a_1404_ = lean_ctor_get(v___x_1402_, 1);
lean_inc(v_a_1404_);
lean_dec_ref_known(v___x_1402_, 2);
v_fst_1405_ = lean_ctor_get(v_a_1403_, 0);
lean_inc(v_fst_1405_);
v_snd_1406_ = lean_ctor_get(v_a_1403_, 1);
lean_inc(v_snd_1406_);
lean_dec(v_a_1403_);
v___x_1407_ = lean_unsigned_to_nat(1u);
v___x_1408_ = lean_nat_add(v_offset_1359_, v___x_1407_);
lean_dec(v_offset_1359_);
lean_inc_ref(v_body_1400_);
v___x_1409_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_body_1400_, v___x_1408_, v_snd_1406_, v_a_1361_, v_a_1362_, v_a_1404_);
if (lean_ptr_tag(v___x_1409_) == 0)
{
lean_object* v_a_1410_; lean_object* v_a_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1435_; 
v_a_1410_ = lean_ctor_get(v___x_1409_, 0);
v_a_1411_ = lean_ctor_get(v___x_1409_, 1);
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1413_ = v___x_1409_;
v_isShared_1414_ = v_isSharedCheck_1435_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_a_1411_);
lean_inc(v_a_1410_);
lean_dec(v___x_1409_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1435_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v_fst_1415_; lean_object* v_snd_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1434_; 
v_fst_1415_ = lean_ctor_get(v_a_1410_, 0);
v_snd_1416_ = lean_ctor_get(v_a_1410_, 1);
v_isSharedCheck_1434_ = !lean_is_exclusive(v_a_1410_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1418_ = v_a_1410_;
v_isShared_1419_ = v_isSharedCheck_1434_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_snd_1416_);
lean_inc(v_fst_1415_);
lean_dec(v_a_1410_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1434_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
size_t v___x_1420_; size_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1420_ = lean_ptr_addr(v_binderType_1399_);
v___x_1421_ = lean_ptr_addr(v_fst_1405_);
v___x_1422_ = lean_usize_dec_eq(v___x_1420_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; 
lean_inc(v_binderName_1398_);
lean_del_object(v___x_1418_);
lean_del_object(v___x_1413_);
lean_dec_ref_known(v_e_1358_, 3);
v___x_1423_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4(v_binderName_1398_, v_binderInfo_1401_, v_fst_1405_, v_fst_1415_, v_snd_1416_, v_a_1361_, v_a_1362_, v_a_1411_);
return v___x_1423_;
}
else
{
size_t v___x_1424_; size_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1424_ = lean_ptr_addr(v_body_1400_);
v___x_1425_ = lean_ptr_addr(v_fst_1415_);
v___x_1426_ = lean_usize_dec_eq(v___x_1424_, v___x_1425_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; 
lean_inc(v_binderName_1398_);
lean_del_object(v___x_1418_);
lean_del_object(v___x_1413_);
lean_dec_ref_known(v_e_1358_, 3);
v___x_1427_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__4(v_binderName_1398_, v_binderInfo_1401_, v_fst_1405_, v_fst_1415_, v_snd_1416_, v_a_1361_, v_a_1362_, v_a_1411_);
return v___x_1427_;
}
else
{
lean_object* v___x_1429_; 
lean_dec(v_fst_1415_);
lean_dec(v_fst_1405_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 0, v_e_1358_);
v___x_1429_ = v___x_1418_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_snd_1416_);
v___x_1429_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1431_; 
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 0, v___x_1429_);
v___x_1431_ = v___x_1413_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_a_1411_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1405_);
lean_dec_ref_known(v_e_1358_, 3);
return v___x_1409_;
}
}
else
{
lean_dec_ref_known(v_e_1358_, 3);
lean_dec(v_offset_1359_);
return v___x_1402_;
}
}
case 7:
{
lean_object* v_binderName_1436_; lean_object* v_binderType_1437_; lean_object* v_body_1438_; uint8_t v_binderInfo_1439_; lean_object* v___x_1440_; 
v_binderName_1436_ = lean_ctor_get(v_e_1358_, 0);
v_binderType_1437_ = lean_ctor_get(v_e_1358_, 1);
v_body_1438_ = lean_ctor_get(v_e_1358_, 2);
v_binderInfo_1439_ = lean_ctor_get_uint8(v_e_1358_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1359_);
lean_inc_ref(v_binderType_1437_);
v___x_1440_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_binderType_1437_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1440_) == 0)
{
lean_object* v_a_1441_; lean_object* v_a_1442_; lean_object* v_fst_1443_; lean_object* v_snd_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v_a_1441_ = lean_ctor_get(v___x_1440_, 0);
lean_inc(v_a_1441_);
v_a_1442_ = lean_ctor_get(v___x_1440_, 1);
lean_inc(v_a_1442_);
lean_dec_ref_known(v___x_1440_, 2);
v_fst_1443_ = lean_ctor_get(v_a_1441_, 0);
lean_inc(v_fst_1443_);
v_snd_1444_ = lean_ctor_get(v_a_1441_, 1);
lean_inc(v_snd_1444_);
lean_dec(v_a_1441_);
v___x_1445_ = lean_unsigned_to_nat(1u);
v___x_1446_ = lean_nat_add(v_offset_1359_, v___x_1445_);
lean_dec(v_offset_1359_);
lean_inc_ref(v_body_1438_);
v___x_1447_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_body_1438_, v___x_1446_, v_snd_1444_, v_a_1361_, v_a_1362_, v_a_1442_);
if (lean_ptr_tag(v___x_1447_) == 0)
{
lean_object* v_a_1448_; lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1473_; 
v_a_1448_ = lean_ctor_get(v___x_1447_, 0);
v_a_1449_ = lean_ctor_get(v___x_1447_, 1);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1451_ = v___x_1447_;
v_isShared_1452_ = v_isSharedCheck_1473_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_inc(v_a_1448_);
lean_dec(v___x_1447_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1473_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v_fst_1453_; lean_object* v_snd_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1472_; 
v_fst_1453_ = lean_ctor_get(v_a_1448_, 0);
v_snd_1454_ = lean_ctor_get(v_a_1448_, 1);
v_isSharedCheck_1472_ = !lean_is_exclusive(v_a_1448_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1456_ = v_a_1448_;
v_isShared_1457_ = v_isSharedCheck_1472_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_snd_1454_);
lean_inc(v_fst_1453_);
lean_dec(v_a_1448_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1472_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
size_t v___x_1458_; size_t v___x_1459_; uint8_t v___x_1460_; 
v___x_1458_ = lean_ptr_addr(v_binderType_1437_);
v___x_1459_ = lean_ptr_addr(v_fst_1443_);
v___x_1460_ = lean_usize_dec_eq(v___x_1458_, v___x_1459_);
if (v___x_1460_ == 0)
{
lean_object* v___x_1461_; 
lean_inc(v_binderName_1436_);
lean_del_object(v___x_1456_);
lean_del_object(v___x_1451_);
lean_dec_ref_known(v_e_1358_, 3);
v___x_1461_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5(v_binderName_1436_, v_binderInfo_1439_, v_fst_1443_, v_fst_1453_, v_snd_1454_, v_a_1361_, v_a_1362_, v_a_1449_);
return v___x_1461_;
}
else
{
size_t v___x_1462_; size_t v___x_1463_; uint8_t v___x_1464_; 
v___x_1462_ = lean_ptr_addr(v_body_1438_);
v___x_1463_ = lean_ptr_addr(v_fst_1453_);
v___x_1464_ = lean_usize_dec_eq(v___x_1462_, v___x_1463_);
if (v___x_1464_ == 0)
{
lean_object* v___x_1465_; 
lean_inc(v_binderName_1436_);
lean_del_object(v___x_1456_);
lean_del_object(v___x_1451_);
lean_dec_ref_known(v_e_1358_, 3);
v___x_1465_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__5(v_binderName_1436_, v_binderInfo_1439_, v_fst_1443_, v_fst_1453_, v_snd_1454_, v_a_1361_, v_a_1362_, v_a_1449_);
return v___x_1465_;
}
else
{
lean_object* v___x_1467_; 
lean_dec(v_fst_1453_);
lean_dec(v_fst_1443_);
if (v_isShared_1457_ == 0)
{
lean_ctor_set(v___x_1456_, 0, v_e_1358_);
v___x_1467_ = v___x_1456_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_snd_1454_);
v___x_1467_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1469_; 
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v___x_1467_);
v___x_1469_ = v___x_1451_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_a_1449_);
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
}
}
else
{
lean_dec(v_fst_1443_);
lean_dec_ref_known(v_e_1358_, 3);
return v___x_1447_;
}
}
else
{
lean_dec_ref_known(v_e_1358_, 3);
lean_dec(v_offset_1359_);
return v___x_1440_;
}
}
case 8:
{
lean_object* v_declName_1474_; lean_object* v_type_1475_; lean_object* v_value_1476_; lean_object* v_body_1477_; uint8_t v_nondep_1478_; lean_object* v___x_1479_; 
v_declName_1474_ = lean_ctor_get(v_e_1358_, 0);
v_type_1475_ = lean_ctor_get(v_e_1358_, 1);
v_value_1476_ = lean_ctor_get(v_e_1358_, 2);
v_body_1477_ = lean_ctor_get(v_e_1358_, 3);
v_nondep_1478_ = lean_ctor_get_uint8(v_e_1358_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1359_);
lean_inc_ref(v_type_1475_);
v___x_1479_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_type_1475_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1479_) == 0)
{
lean_object* v_a_1480_; lean_object* v_a_1481_; lean_object* v_fst_1482_; lean_object* v_snd_1483_; lean_object* v___x_1484_; 
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1480_);
v_a_1481_ = lean_ctor_get(v___x_1479_, 1);
lean_inc(v_a_1481_);
lean_dec_ref_known(v___x_1479_, 2);
v_fst_1482_ = lean_ctor_get(v_a_1480_, 0);
lean_inc(v_fst_1482_);
v_snd_1483_ = lean_ctor_get(v_a_1480_, 1);
lean_inc(v_snd_1483_);
lean_dec(v_a_1480_);
lean_inc(v_offset_1359_);
lean_inc_ref(v_value_1476_);
v___x_1484_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_value_1476_, v_offset_1359_, v_snd_1483_, v_a_1361_, v_a_1362_, v_a_1481_);
if (lean_ptr_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v_a_1486_; lean_object* v_fst_1487_; lean_object* v_snd_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
lean_inc(v_a_1485_);
v_a_1486_ = lean_ctor_get(v___x_1484_, 1);
lean_inc(v_a_1486_);
lean_dec_ref_known(v___x_1484_, 2);
v_fst_1487_ = lean_ctor_get(v_a_1485_, 0);
lean_inc(v_fst_1487_);
v_snd_1488_ = lean_ctor_get(v_a_1485_, 1);
lean_inc(v_snd_1488_);
lean_dec(v_a_1485_);
v___x_1489_ = lean_unsigned_to_nat(1u);
v___x_1490_ = lean_nat_add(v_offset_1359_, v___x_1489_);
lean_dec(v_offset_1359_);
lean_inc_ref(v_body_1477_);
v___x_1491_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_body_1477_, v___x_1490_, v_snd_1488_, v_a_1361_, v_a_1362_, v_a_1486_);
if (lean_ptr_tag(v___x_1491_) == 0)
{
lean_object* v_a_1492_; lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1521_; 
v_a_1492_ = lean_ctor_get(v___x_1491_, 0);
v_a_1493_ = lean_ctor_get(v___x_1491_, 1);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1491_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1495_ = v___x_1491_;
v_isShared_1496_ = v_isSharedCheck_1521_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_inc(v_a_1492_);
lean_dec(v___x_1491_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1521_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v_fst_1497_; lean_object* v_snd_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1520_; 
v_fst_1497_ = lean_ctor_get(v_a_1492_, 0);
v_snd_1498_ = lean_ctor_get(v_a_1492_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v_a_1492_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1500_ = v_a_1492_;
v_isShared_1501_ = v_isSharedCheck_1520_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_snd_1498_);
lean_inc(v_fst_1497_);
lean_dec(v_a_1492_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1520_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
size_t v___x_1502_; size_t v___x_1503_; uint8_t v___x_1504_; 
v___x_1502_ = lean_ptr_addr(v_type_1475_);
v___x_1503_ = lean_ptr_addr(v_fst_1482_);
v___x_1504_ = lean_usize_dec_eq(v___x_1502_, v___x_1503_);
if (v___x_1504_ == 0)
{
lean_object* v___x_1505_; 
lean_inc(v_declName_1474_);
lean_del_object(v___x_1500_);
lean_del_object(v___x_1495_);
lean_dec_ref_known(v_e_1358_, 4);
v___x_1505_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(v_declName_1474_, v_fst_1482_, v_fst_1487_, v_fst_1497_, v_nondep_1478_, v_snd_1498_, v_a_1361_, v_a_1362_, v_a_1493_);
return v___x_1505_;
}
else
{
size_t v___x_1506_; size_t v___x_1507_; uint8_t v___x_1508_; 
v___x_1506_ = lean_ptr_addr(v_value_1476_);
v___x_1507_ = lean_ptr_addr(v_fst_1487_);
v___x_1508_ = lean_usize_dec_eq(v___x_1506_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; 
lean_inc(v_declName_1474_);
lean_del_object(v___x_1500_);
lean_del_object(v___x_1495_);
lean_dec_ref_known(v_e_1358_, 4);
v___x_1509_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(v_declName_1474_, v_fst_1482_, v_fst_1487_, v_fst_1497_, v_nondep_1478_, v_snd_1498_, v_a_1361_, v_a_1362_, v_a_1493_);
return v___x_1509_;
}
else
{
size_t v___x_1510_; size_t v___x_1511_; uint8_t v___x_1512_; 
v___x_1510_ = lean_ptr_addr(v_body_1477_);
v___x_1511_ = lean_ptr_addr(v_fst_1497_);
v___x_1512_ = lean_usize_dec_eq(v___x_1510_, v___x_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; 
lean_inc(v_declName_1474_);
lean_del_object(v___x_1500_);
lean_del_object(v___x_1495_);
lean_dec_ref_known(v_e_1358_, 4);
v___x_1513_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__6(v_declName_1474_, v_fst_1482_, v_fst_1487_, v_fst_1497_, v_nondep_1478_, v_snd_1498_, v_a_1361_, v_a_1362_, v_a_1493_);
return v___x_1513_;
}
else
{
lean_object* v___x_1515_; 
lean_dec(v_fst_1497_);
lean_dec(v_fst_1487_);
lean_dec(v_fst_1482_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 0, v_e_1358_);
v___x_1515_ = v___x_1500_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_snd_1498_);
v___x_1515_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
lean_object* v___x_1517_; 
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 0, v___x_1515_);
v___x_1517_ = v___x_1495_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v___x_1515_);
lean_ctor_set(v_reuseFailAlloc_1518_, 1, v_a_1493_);
v___x_1517_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
return v___x_1517_;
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
lean_dec(v_fst_1487_);
lean_dec(v_fst_1482_);
lean_dec_ref_known(v_e_1358_, 4);
return v___x_1491_;
}
}
else
{
lean_dec(v_fst_1482_);
lean_dec_ref_known(v_e_1358_, 4);
lean_dec(v_offset_1359_);
return v___x_1484_;
}
}
else
{
lean_dec_ref_known(v_e_1358_, 4);
lean_dec(v_offset_1359_);
return v___x_1479_;
}
}
case 10:
{
lean_object* v_data_1522_; lean_object* v_expr_1523_; lean_object* v___x_1524_; 
v_data_1522_ = lean_ctor_get(v_e_1358_, 0);
v_expr_1523_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_expr_1523_);
v___x_1524_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_expr_1523_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; lean_object* v_a_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1546_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
v_a_1526_ = lean_ctor_get(v___x_1524_, 1);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1524_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1528_ = v___x_1524_;
v_isShared_1529_ = v_isSharedCheck_1546_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_a_1526_);
lean_inc(v_a_1525_);
lean_dec(v___x_1524_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1546_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v_fst_1530_; lean_object* v_snd_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1545_; 
v_fst_1530_ = lean_ctor_get(v_a_1525_, 0);
v_snd_1531_ = lean_ctor_get(v_a_1525_, 1);
v_isSharedCheck_1545_ = !lean_is_exclusive(v_a_1525_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1533_ = v_a_1525_;
v_isShared_1534_ = v_isSharedCheck_1545_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_snd_1531_);
lean_inc(v_fst_1530_);
lean_dec(v_a_1525_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1545_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
size_t v___x_1535_; size_t v___x_1536_; uint8_t v___x_1537_; 
v___x_1535_ = lean_ptr_addr(v_expr_1523_);
v___x_1536_ = lean_ptr_addr(v_fst_1530_);
v___x_1537_ = lean_usize_dec_eq(v___x_1535_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; 
lean_inc(v_data_1522_);
lean_del_object(v___x_1533_);
lean_del_object(v___x_1528_);
lean_dec_ref_known(v_e_1358_, 2);
v___x_1538_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__7(v_data_1522_, v_fst_1530_, v_snd_1531_, v_a_1361_, v_a_1362_, v_a_1526_);
return v___x_1538_;
}
else
{
lean_object* v___x_1540_; 
lean_dec(v_fst_1530_);
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 0, v_e_1358_);
v___x_1540_ = v___x_1533_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1544_, 1, v_snd_1531_);
v___x_1540_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
lean_object* v___x_1542_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 0, v___x_1540_);
v___x_1542_ = v___x_1528_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_a_1526_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1358_, 2);
return v___x_1524_;
}
}
case 11:
{
lean_object* v_typeName_1547_; lean_object* v_idx_1548_; lean_object* v_struct_1549_; lean_object* v___x_1550_; 
v_typeName_1547_ = lean_ctor_get(v_e_1358_, 0);
v_idx_1548_ = lean_ctor_get(v_e_1358_, 1);
v_struct_1549_ = lean_ctor_get(v_e_1358_, 2);
lean_inc_ref(v_struct_1549_);
v___x_1550_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1355_, v_varDeps_1356_, v_xs_1357_, v_struct_1549_, v_offset_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
if (lean_ptr_tag(v___x_1550_) == 0)
{
lean_object* v_a_1551_; lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1572_; 
v_a_1551_ = lean_ctor_get(v___x_1550_, 0);
v_a_1552_ = lean_ctor_get(v___x_1550_, 1);
v_isSharedCheck_1572_ = !lean_is_exclusive(v___x_1550_);
if (v_isSharedCheck_1572_ == 0)
{
v___x_1554_ = v___x_1550_;
v_isShared_1555_ = v_isSharedCheck_1572_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_inc(v_a_1551_);
lean_dec(v___x_1550_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1572_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v_fst_1556_; lean_object* v_snd_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1571_; 
v_fst_1556_ = lean_ctor_get(v_a_1551_, 0);
v_snd_1557_ = lean_ctor_get(v_a_1551_, 1);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_a_1551_);
if (v_isSharedCheck_1571_ == 0)
{
v___x_1559_ = v_a_1551_;
v_isShared_1560_ = v_isSharedCheck_1571_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_snd_1557_);
lean_inc(v_fst_1556_);
lean_dec(v_a_1551_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1571_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
size_t v___x_1561_; size_t v___x_1562_; uint8_t v___x_1563_; 
v___x_1561_ = lean_ptr_addr(v_struct_1549_);
v___x_1562_ = lean_ptr_addr(v_fst_1556_);
v___x_1563_ = lean_usize_dec_eq(v___x_1561_, v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; 
lean_inc(v_idx_1548_);
lean_inc(v_typeName_1547_);
lean_del_object(v___x_1559_);
lean_del_object(v___x_1554_);
lean_dec_ref_known(v_e_1358_, 3);
v___x_1564_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__8(v_typeName_1547_, v_idx_1548_, v_fst_1556_, v_snd_1557_, v_a_1361_, v_a_1362_, v_a_1552_);
return v___x_1564_;
}
else
{
lean_object* v___x_1566_; 
lean_dec(v_fst_1556_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 0, v_e_1358_);
v___x_1566_ = v___x_1559_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v_e_1358_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_snd_1557_);
v___x_1566_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
lean_object* v___x_1568_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 0, v___x_1566_);
v___x_1568_ = v___x_1554_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v_a_1552_);
v___x_1568_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
return v___x_1568_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1358_, 3);
return v___x_1550_;
}
}
default: 
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
lean_dec(v_offset_1359_);
lean_dec_ref(v_e_1358_);
v___x_1573_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__3);
v___x_1574_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__9(v___x_1573_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
return v___x_1574_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(lean_object* v_n_1575_, lean_object* v_varDeps_1576_, lean_object* v_xs_1577_, lean_object* v_e_1578_, lean_object* v_offset_1579_, lean_object* v_a_1580_, uint8_t v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_){
_start:
{
lean_object* v_key_1584_; lean_object* v_a_1586_; lean_object* v___x_1599_; 
lean_inc(v_offset_1579_);
lean_inc_ref(v_e_1578_);
v_key_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1584_, 0, v_e_1578_);
lean_ctor_set(v_key_1584_, 1, v_offset_1579_);
v___x_1599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg(v_a_1580_, v_key_1584_);
if (lean_obj_tag(v___x_1599_) == 1)
{
lean_object* v_val_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
lean_dec_ref_known(v_key_1584_, 2);
lean_dec(v_offset_1579_);
lean_dec_ref(v_e_1578_);
v_val_1600_ = lean_ctor_get(v___x_1599_, 0);
lean_inc(v_val_1600_);
lean_dec_ref_known(v___x_1599_, 1);
v___x_1601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1601_, 0, v_val_1600_);
lean_ctor_set(v___x_1601_, 1, v_a_1580_);
v___x_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
lean_ctor_set(v___x_1602_, 1, v_a_1583_);
return v___x_1602_;
}
else
{
lean_object* v___x_1603_; uint8_t v___x_1604_; 
lean_dec(v___x_1599_);
v___x_1603_ = l_Lean_Expr_looseBVarRange(v_e_1578_);
v___x_1604_ = lean_nat_dec_le(v___x_1603_, v_offset_1579_);
lean_dec(v___x_1603_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Expr_getAppFn(v_e_1578_);
if (lean_ptr_tag(v___x_1605_) == 0)
{
lean_object* v_deBruijnIndex_1606_; uint8_t v___x_1607_; 
v_deBruijnIndex_1606_ = lean_ctor_get(v___x_1605_, 0);
lean_inc(v_deBruijnIndex_1606_);
lean_dec_ref_known(v___x_1605_, 1);
v___x_1607_ = lean_nat_dec_le(v_offset_1579_, v_deBruijnIndex_1606_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; 
lean_dec(v_deBruijnIndex_1606_);
lean_dec(v_offset_1579_);
v___x_1608_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_);
return v___x_1608_;
}
else
{
lean_object* v___x_1609_; uint8_t v___x_1610_; 
v___x_1609_ = lean_nat_add(v_offset_1579_, v_n_1575_);
v___x_1610_ = lean_nat_dec_lt(v_deBruijnIndex_1606_, v___x_1609_);
lean_dec(v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
lean_dec(v_offset_1579_);
lean_dec_ref(v_e_1578_);
v___x_1611_ = lean_nat_sub(v_deBruijnIndex_1606_, v_n_1575_);
lean_dec(v_deBruijnIndex_1606_);
v___x_1612_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___redArg(v___x_1611_, v_a_1583_);
if (lean_ptr_tag(v___x_1612_) == 0)
{
lean_object* v_a_1613_; lean_object* v_a_1614_; lean_object* v___x_1615_; 
v_a_1613_ = lean_ctor_get(v___x_1612_, 0);
lean_inc(v_a_1613_);
v_a_1614_ = lean_ctor_get(v___x_1612_, 1);
lean_inc(v_a_1614_);
lean_dec_ref_known(v___x_1612_, 2);
v___x_1615_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_a_1613_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1614_);
return v___x_1615_;
}
else
{
lean_object* v_a_1616_; lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1624_; 
lean_dec_ref_known(v_key_1584_, 2);
lean_dec_ref(v_a_1580_);
v_a_1616_ = lean_ctor_get(v___x_1612_, 0);
v_a_1617_ = lean_ctor_get(v___x_1612_, 1);
v_isSharedCheck_1624_ = !lean_is_exclusive(v___x_1612_);
if (v_isSharedCheck_1624_ == 0)
{
v___x_1619_ = v___x_1612_;
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_inc(v_a_1616_);
lean_dec(v___x_1612_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1622_; 
if (v_isShared_1620_ == 0)
{
v___x_1622_ = v___x_1619_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v_a_1616_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v_a_1617_);
v___x_1622_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
return v___x_1622_;
}
}
}
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v_i_1629_; lean_object* v___x_1630_; lean_object* v_expectedNumArgs_1631_; lean_object* v_numArgs_1632_; uint8_t v___x_1633_; 
v___x_1625_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0);
v___x_1626_ = lean_nat_sub(v_deBruijnIndex_1606_, v_offset_1579_);
lean_dec(v_deBruijnIndex_1606_);
v___x_1627_ = lean_nat_sub(v_n_1575_, v___x_1626_);
lean_dec(v___x_1626_);
v___x_1628_ = lean_unsigned_to_nat(1u);
v_i_1629_ = lean_nat_sub(v___x_1627_, v___x_1628_);
lean_dec(v___x_1627_);
v___x_1630_ = lean_array_get_borrowed(v___x_1625_, v_varDeps_1576_, v_i_1629_);
v_expectedNumArgs_1631_ = lean_array_get_size(v___x_1630_);
v_numArgs_1632_ = l_Lean_Expr_getAppNumArgs(v_e_1578_);
v___x_1633_ = lean_nat_dec_lt(v_expectedNumArgs_1631_, v_numArgs_1632_);
if (v___x_1633_ == 0)
{
uint8_t v___x_1634_; 
v___x_1634_ = lean_nat_dec_eq(v_numArgs_1632_, v_expectedNumArgs_1631_);
lean_dec(v_numArgs_1632_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
lean_dec(v_i_1629_);
v___x_1635_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4);
v___x_1636_ = l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1(v___x_1635_, v_a_1581_, v_a_1582_, v_a_1583_);
if (lean_ptr_tag(v___x_1636_) == 0)
{
lean_object* v_a_1637_; 
v_a_1637_ = lean_ctor_get(v___x_1636_, 0);
if (lean_obj_tag(v_a_1637_) == 1)
{
lean_object* v_a_1638_; lean_object* v_val_1639_; lean_object* v___x_1640_; 
lean_inc_ref(v_a_1637_);
lean_dec(v_offset_1579_);
lean_dec_ref(v_e_1578_);
v_a_1638_ = lean_ctor_get(v___x_1636_, 1);
lean_inc(v_a_1638_);
lean_dec_ref_known(v___x_1636_, 2);
v_val_1639_ = lean_ctor_get(v_a_1637_, 0);
lean_inc(v_val_1639_);
lean_dec_ref_known(v_a_1637_, 1);
v___x_1640_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_val_1639_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1638_);
return v___x_1640_;
}
else
{
lean_object* v_a_1641_; 
v_a_1641_ = lean_ctor_get(v___x_1636_, 1);
lean_inc(v_a_1641_);
lean_dec_ref_known(v___x_1636_, 2);
v_a_1586_ = v_a_1641_;
goto v___jp_1585_;
}
}
else
{
lean_object* v_a_1642_; lean_object* v_a_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1650_; 
lean_dec_ref_known(v_key_1584_, 2);
lean_dec_ref(v_a_1580_);
lean_dec(v_offset_1579_);
lean_dec_ref(v_e_1578_);
v_a_1642_ = lean_ctor_get(v___x_1636_, 0);
v_a_1643_ = lean_ctor_get(v___x_1636_, 1);
v_isSharedCheck_1650_ = !lean_is_exclusive(v___x_1636_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1645_ = v___x_1636_;
v_isShared_1646_ = v_isSharedCheck_1650_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_a_1643_);
lean_inc(v_a_1642_);
lean_dec(v___x_1636_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1650_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___x_1648_; 
if (v_isShared_1646_ == 0)
{
v___x_1648_ = v___x_1645_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v_a_1642_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_a_1643_);
v___x_1648_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
return v___x_1648_;
}
}
}
}
else
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
lean_dec(v_offset_1579_);
lean_dec_ref(v_e_1578_);
v___x_1651_ = lean_array_fget_borrowed(v_xs_1577_, v_i_1629_);
lean_dec(v_i_1629_);
lean_inc(v___x_1651_);
v___x_1652_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v___x_1651_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_);
return v___x_1652_;
}
}
else
{
lean_dec(v_numArgs_1632_);
lean_dec(v_i_1629_);
v_a_1586_ = v_a_1583_;
goto v___jp_1585_;
}
}
}
}
else
{
lean_dec_ref(v___x_1605_);
v_a_1586_ = v_a_1583_;
goto v___jp_1585_;
}
}
else
{
lean_object* v___x_1653_; 
lean_dec(v_offset_1579_);
v___x_1653_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_);
return v___x_1653_;
}
}
v___jp_1585_:
{
switch(lean_ptr_tag(v_e_1578_))
{
case 9:
{
lean_object* v___x_1587_; 
lean_dec(v_offset_1579_);
v___x_1587_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1587_;
}
case 2:
{
lean_object* v___x_1588_; 
lean_dec(v_offset_1579_);
v___x_1588_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1588_;
}
case 0:
{
lean_object* v___x_1589_; 
lean_dec(v_offset_1579_);
v___x_1589_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1589_;
}
case 1:
{
lean_object* v___x_1590_; 
lean_dec(v_offset_1579_);
v___x_1590_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1590_;
}
case 4:
{
lean_object* v___x_1591_; 
lean_dec(v_offset_1579_);
v___x_1591_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1591_;
}
case 3:
{
lean_object* v___x_1592_; 
lean_dec(v_offset_1579_);
v___x_1592_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_e_1578_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
return v___x_1592_;
}
default: 
{
lean_object* v___x_1593_; 
v___x_1593_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2(v_n_1575_, v_varDeps_1576_, v_xs_1577_, v_e_1578_, v_offset_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1586_);
if (lean_ptr_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; lean_object* v_a_1595_; lean_object* v_fst_1596_; lean_object* v_snd_1597_; lean_object* v___x_1598_; 
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1594_);
v_a_1595_ = lean_ctor_get(v___x_1593_, 1);
lean_inc(v_a_1595_);
lean_dec_ref_known(v___x_1593_, 2);
v_fst_1596_ = lean_ctor_get(v_a_1594_, 0);
lean_inc(v_fst_1596_);
v_snd_1597_ = lean_ctor_get(v_a_1594_, 1);
lean_inc(v_snd_1597_);
lean_dec(v_a_1594_);
v___x_1598_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1584_, v_fst_1596_, v_snd_1597_, v_a_1581_, v_a_1582_, v_a_1595_);
return v___x_1598_;
}
else
{
lean_dec_ref_known(v_key_1584_, 2);
return v___x_1593_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___boxed(lean_object* v_n_1654_, lean_object* v_varDeps_1655_, lean_object* v_xs_1656_, lean_object* v_e_1657_, lean_object* v_offset_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_){
_start:
{
uint8_t v_a_boxed_1663_; lean_object* v_res_1664_; 
v_a_boxed_1663_ = lean_unbox(v_a_1660_);
v_res_1664_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2(v_n_1654_, v_varDeps_1655_, v_xs_1656_, v_e_1657_, v_offset_1658_, v_a_1659_, v_a_boxed_1663_, v_a_1661_, v_a_1662_);
lean_dec_ref(v_a_1661_);
lean_dec_ref(v_xs_1656_);
lean_dec_ref(v_varDeps_1655_);
lean_dec(v_n_1654_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___boxed(lean_object* v_n_1665_, lean_object* v_varDeps_1666_, lean_object* v_xs_1667_, lean_object* v_e_1668_, lean_object* v_offset_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_){
_start:
{
uint8_t v_a_boxed_1674_; lean_object* v_res_1675_; 
v_a_boxed_1674_ = lean_unbox(v_a_1671_);
v_res_1675_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2(v_n_1665_, v_varDeps_1666_, v_xs_1667_, v_e_1668_, v_offset_1669_, v_a_1670_, v_a_boxed_1674_, v_a_1672_, v_a_1673_);
lean_dec_ref(v_a_1672_);
lean_dec_ref(v_xs_1667_);
lean_dec_ref(v_varDeps_1666_);
lean_dec(v_n_1665_);
return v_res_1675_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1676_ = lean_box(0);
v___x_1677_ = lean_unsigned_to_nat(16u);
v___x_1678_ = lean_mk_array(v___x_1677_, v___x_1676_);
return v___x_1678_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1679_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__0);
v___x_1680_ = lean_unsigned_to_nat(0u);
v___x_1681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1680_);
lean_ctor_set(v___x_1681_, 1, v___x_1679_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0(lean_object* v_e_1682_, lean_object* v_n_1683_, lean_object* v_varDeps_1684_, lean_object* v_xs_1685_, uint8_t v_debug_1686_, lean_object* v___x_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_){
_start:
{
lean_object* v___x_1690_; lean_object* v_a_1692_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1690_ = lean_unsigned_to_nat(0u);
v___x_1720_ = l_Lean_Expr_looseBVarRange(v_e_1682_);
v___x_1721_ = lean_nat_dec_le(v___x_1720_, v___x_1690_);
lean_dec(v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lean_Expr_getAppFn(v_e_1682_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_deBruijnIndex_1723_; uint8_t v___x_1724_; 
v_deBruijnIndex_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_deBruijnIndex_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = lean_nat_dec_le(v___x_1690_, v_deBruijnIndex_1723_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1725_; 
lean_dec(v_deBruijnIndex_1723_);
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_e_1682_);
lean_ctor_set(v___x_1725_, 1, v___y_1689_);
return v___x_1725_;
}
else
{
uint8_t v___x_1726_; 
v___x_1726_ = lean_nat_dec_lt(v_deBruijnIndex_1723_, v_n_1683_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_dec_ref(v_e_1682_);
v___x_1727_ = lean_nat_sub(v_deBruijnIndex_1723_, v_n_1683_);
lean_dec(v_deBruijnIndex_1723_);
v___x_1728_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__0___redArg(v___x_1727_, v___y_1689_);
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v_i_1731_; lean_object* v___x_1732_; lean_object* v_expectedNumArgs_1733_; lean_object* v_numArgs_1734_; uint8_t v___x_1735_; 
v___x_1729_ = lean_nat_sub(v_n_1683_, v_deBruijnIndex_1723_);
lean_dec(v_deBruijnIndex_1723_);
v___x_1730_ = lean_unsigned_to_nat(1u);
v_i_1731_ = lean_nat_sub(v___x_1729_, v___x_1730_);
lean_dec(v___x_1729_);
v___x_1732_ = lean_array_get_borrowed(v___x_1687_, v_varDeps_1684_, v_i_1731_);
v_expectedNumArgs_1733_ = lean_array_get_size(v___x_1732_);
v_numArgs_1734_ = l_Lean_Expr_getAppNumArgs(v_e_1682_);
v___x_1735_ = lean_nat_dec_lt(v_expectedNumArgs_1733_, v_numArgs_1734_);
if (v___x_1735_ == 0)
{
uint8_t v___x_1736_; 
v___x_1736_ = lean_nat_dec_eq(v_numArgs_1734_, v_expectedNumArgs_1733_);
lean_dec(v_numArgs_1734_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; lean_object* v___x_1738_; 
lean_dec(v_i_1731_);
v___x_1737_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__4);
v___x_1738_ = l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__1(v___x_1737_, v_debug_1686_, v___y_1688_, v___y_1689_);
if (lean_ptr_tag(v___x_1738_) == 0)
{
lean_object* v_a_1739_; 
v_a_1739_ = lean_ctor_get(v___x_1738_, 0);
if (lean_obj_tag(v_a_1739_) == 1)
{
lean_object* v_a_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1748_; 
lean_inc_ref(v_a_1739_);
lean_dec_ref(v_e_1682_);
v_a_1740_ = lean_ctor_get(v___x_1738_, 1);
v_isSharedCheck_1748_ = !lean_is_exclusive(v___x_1738_);
if (v_isSharedCheck_1748_ == 0)
{
lean_object* v_unused_1749_; 
v_unused_1749_ = lean_ctor_get(v___x_1738_, 0);
lean_dec(v_unused_1749_);
v___x_1742_ = v___x_1738_;
v_isShared_1743_ = v_isSharedCheck_1748_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_a_1740_);
lean_dec(v___x_1738_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1748_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v_val_1744_; lean_object* v___x_1746_; 
v_val_1744_ = lean_ctor_get(v_a_1739_, 0);
lean_inc(v_val_1744_);
lean_dec_ref_known(v_a_1739_, 1);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 0, v_val_1744_);
v___x_1746_ = v___x_1742_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_val_1744_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v_a_1740_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
else
{
lean_object* v_a_1750_; 
v_a_1750_ = lean_ctor_get(v___x_1738_, 1);
lean_inc(v_a_1750_);
lean_dec_ref_known(v___x_1738_, 2);
v_a_1692_ = v_a_1750_;
goto v___jp_1691_;
}
}
else
{
lean_object* v_a_1751_; lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1759_; 
lean_dec_ref(v_e_1682_);
v_a_1751_ = lean_ctor_get(v___x_1738_, 0);
v_a_1752_ = lean_ctor_get(v___x_1738_, 1);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1738_);
if (v_isSharedCheck_1759_ == 0)
{
v___x_1754_ = v___x_1738_;
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_inc(v_a_1751_);
lean_dec(v___x_1738_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_a_1751_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_a_1752_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
}
else
{
lean_object* v___x_1760_; lean_object* v___x_1761_; 
lean_dec_ref(v_e_1682_);
v___x_1760_ = lean_array_fget_borrowed(v_xs_1685_, v_i_1731_);
lean_dec(v_i_1731_);
lean_inc(v___x_1760_);
v___x_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1760_);
lean_ctor_set(v___x_1761_, 1, v___y_1689_);
return v___x_1761_;
}
}
else
{
lean_dec(v_numArgs_1734_);
lean_dec(v_i_1731_);
v_a_1692_ = v___y_1689_;
goto v___jp_1691_;
}
}
}
}
else
{
lean_dec_ref(v___x_1722_);
v_a_1692_ = v___y_1689_;
goto v___jp_1691_;
}
}
else
{
lean_object* v___x_1762_; 
v___x_1762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1762_, 0, v_e_1682_);
lean_ctor_set(v___x_1762_, 1, v___y_1689_);
return v___x_1762_;
}
v___jp_1691_:
{
switch(lean_ptr_tag(v_e_1682_))
{
case 9:
{
lean_object* v___x_1693_; 
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v_e_1682_);
lean_ctor_set(v___x_1693_, 1, v_a_1692_);
return v___x_1693_;
}
case 2:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1694_, 0, v_e_1682_);
lean_ctor_set(v___x_1694_, 1, v_a_1692_);
return v___x_1694_;
}
case 0:
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1695_, 0, v_e_1682_);
lean_ctor_set(v___x_1695_, 1, v_a_1692_);
return v___x_1695_;
}
case 1:
{
lean_object* v___x_1696_; 
v___x_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1696_, 0, v_e_1682_);
lean_ctor_set(v___x_1696_, 1, v_a_1692_);
return v___x_1696_;
}
case 4:
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_e_1682_);
lean_ctor_set(v___x_1697_, 1, v_a_1692_);
return v___x_1697_;
}
case 3:
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v_e_1682_);
lean_ctor_set(v___x_1698_, 1, v_a_1692_);
return v___x_1698_;
}
default: 
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___closed__1);
v___x_1700_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2(v_n_1683_, v_varDeps_1684_, v_xs_1685_, v_e_1682_, v___x_1690_, v___x_1699_, v_debug_1686_, v___y_1688_, v_a_1692_);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_object* v_a_1701_; lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1710_; 
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
v_a_1702_ = lean_ctor_get(v___x_1700_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1704_ = v___x_1700_;
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_inc(v_a_1701_);
lean_dec(v___x_1700_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v_fst_1706_; lean_object* v___x_1708_; 
v_fst_1706_ = lean_ctor_get(v_a_1701_, 0);
lean_inc(v_fst_1706_);
lean_dec(v_a_1701_);
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 0, v_fst_1706_);
v___x_1708_ = v___x_1704_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_fst_1706_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v_a_1702_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
else
{
lean_object* v_a_1711_; lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1719_; 
v_a_1711_ = lean_ctor_get(v___x_1700_, 0);
v_a_1712_ = lean_ctor_get(v___x_1700_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1714_ = v___x_1700_;
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_inc(v_a_1711_);
lean_dec(v___x_1700_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_a_1711_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_a_1712_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___boxed(lean_object* v_e_1763_, lean_object* v_n_1764_, lean_object* v_varDeps_1765_, lean_object* v_xs_1766_, lean_object* v_debug_1767_, lean_object* v___x_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
uint8_t v_debug_boxed_1771_; lean_object* v_res_1772_; 
v_debug_boxed_1771_ = lean_unbox(v_debug_1767_);
v_res_1772_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0(v_e_1763_, v_n_1764_, v_varDeps_1765_, v_xs_1766_, v_debug_boxed_1771_, v___x_1768_, v___y_1769_, v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec_ref(v___x_1768_);
lean_dec_ref(v_xs_1766_);
lean_dec_ref(v_varDeps_1765_);
lean_dec(v_n_1764_);
return v_res_1772_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2(void){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1775_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2));
v___x_1776_ = lean_unsigned_to_nat(16u);
v___x_1777_ = lean_unsigned_to_nat(62u);
v___x_1778_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__1));
v___x_1779_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__0));
v___x_1780_ = l_mkPanicMessageWithDecl(v___x_1779_, v___x_1778_, v___x_1777_, v___x_1776_, v___x_1775_);
return v___x_1780_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps(lean_object* v_e_1781_, lean_object* v_xs_1782_, lean_object* v_varDeps_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_){
_start:
{
lean_object* v___x_1791_; lean_object* v_n_1792_; lean_object* v___x_1793_; uint8_t v_debug_1794_; lean_object* v___x_1795_; lean_object* v___f_1796_; lean_object* v___x_1797_; lean_object* v_env_1798_; uint8_t v___x_1799_; lean_object* v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
v___x_1791_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__0);
v_n_1792_ = lean_array_get_size(v_xs_1782_);
v___x_1793_ = lean_st_ref_get(v_a_1785_);
v_debug_1794_ = lean_ctor_get_uint8(v___x_1793_, sizeof(void*)*13);
lean_dec(v___x_1793_);
v___x_1795_ = lean_box(v_debug_1794_);
v___f_1796_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___lam__0___boxed), 8, 6);
lean_closure_set(v___f_1796_, 0, v_e_1781_);
lean_closure_set(v___f_1796_, 1, v_n_1792_);
lean_closure_set(v___f_1796_, 2, v_varDeps_1783_);
lean_closure_set(v___f_1796_, 3, v_xs_1782_);
lean_closure_set(v___f_1796_, 4, v___x_1795_);
lean_closure_set(v___f_1796_, 5, v___x_1791_);
v___x_1797_ = lean_st_ref_get(v_a_1789_);
v_env_1798_ = lean_ctor_get(v___x_1797_, 0);
lean_inc_ref(v_env_1798_);
lean_dec(v___x_1797_);
v___x_1799_ = 0;
v___x_1800_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1800_, 0, v_env_1798_);
lean_ctor_set_uint8(v___x_1800_, sizeof(void*)*1, v___x_1799_);
lean_ctor_set_uint8(v___x_1800_, sizeof(void*)*1 + 1, v___x_1799_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1796_, v___x_1800_, v_a_1785_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
if (v___y_1802_ == 0)
{
if (lean_obj_tag(v___y_1801_) == 0)
{
lean_object* v___x_1803_; 
lean_dec_ref_known(v___y_1801_, 1);
v___x_1803_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(v___x_1803_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
}
else
{
lean_object* v_a_1806_; uint8_t v_tag_1807_; 
v_a_1806_ = lean_ctor_get(v___y_1801_, 0);
lean_inc(v_a_1806_);
lean_dec_ref_known(v___y_1801_, 1);
v_tag_1807_ = 0;
struct lean_results_1 _res = {v_a_1806_, v_tag_1807_};
return _res;
}
}
else
{
uint8_t v_tag_1808_; 
v_tag_1808_ = 1;
struct lean_results_1 _res = {v___y_1801_, v_tag_1808_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps___boxed(lean_object* v_e_1809_, lean_object* v_xs_1810_, lean_object* v_varDeps_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps(v_e_1809_, v_xs_1810_, v_varDeps_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
lean_dec(v_a_1815_);
lean_dec_ref(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec_ref(v_a_1812_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_1820_, lean_object* v_m_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___redArg(v_m_1821_, v_a_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4___boxed(lean_object* v_00_u03b2_1824_, lean_object* v_m_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4(v_00_u03b2_1824_, v_m_1825_, v_a_1826_);
lean_dec_ref(v_a_1826_);
lean_dec_ref(v_m_1825_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12(lean_object* v_00_u03b2_1828_, lean_object* v_a_1829_, lean_object* v_x_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___redArg(v_a_1829_, v_x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12___boxed(lean_object* v_00_u03b2_1832_, lean_object* v_a_1833_, lean_object* v_x_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2_spec__4_spec__12(v_00_u03b2_1832_, v_a_1833_, v_x_1834_);
lean_dec(v_x_1834_);
lean_dec_ref(v_a_1833_);
return v_res_1835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg(lean_object* v_name_1836_, lean_object* v_type_1837_, lean_object* v_val_1838_, lean_object* v_k_1839_, uint8_t v_nondep_1840_, uint8_t v_kind_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
lean_object* v___f_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; 
lean_inc(v___y_1843_);
lean_inc_ref(v___y_1842_);
v___f_1849_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go_spec__4_spec__4___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1849_, 0, v_k_1839_);
lean_closure_set(v___f_1849_, 1, v___y_1842_);
lean_closure_set(v___f_1849_, 2, v___y_1843_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1836_, v_type_1837_, v_val_1838_, v___f_1849_, v_nondep_1840_, v_kind_1841_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
struct lean_results_1 _res = {v___y_1850_, v___y_1851_};
return _res;
}
else
{
uint8_t v_tag_1852_; 
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1850_, v_tag_1852_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg___boxed(lean_object* v_name_1853_, lean_object* v_type_1854_, lean_object* v_val_1855_, lean_object* v_k_1856_, lean_object* v_nondep_1857_, lean_object* v_kind_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_){
_start:
{
uint8_t v_nondep_boxed_1866_; uint8_t v_kind_boxed_1867_; lean_object* v_res_1868_; 
v_nondep_boxed_1866_ = lean_unbox(v_nondep_1857_);
v_kind_boxed_1867_ = lean_unbox(v_kind_1858_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg(v_name_1853_, v_type_1854_, v_val_1855_, v_k_1856_, v_nondep_boxed_1866_, v_kind_boxed_1867_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec(v___y_1864_);
lean_dec_ref(v___y_1863_);
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
return v_res_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1(lean_object* v_00_u03b1_1869_, lean_object* v_name_1870_, lean_object* v_type_1871_, lean_object* v_val_1872_, lean_object* v_k_1873_, uint8_t v_nondep_1874_, uint8_t v_kind_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg(v_name_1870_, v_type_1871_, v_val_1872_, v_k_1873_, v_nondep_1874_, v_kind_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___boxed(lean_object* v_00_u03b1_1885_, lean_object* v_name_1886_, lean_object* v_type_1887_, lean_object* v_val_1888_, lean_object* v_k_1889_, lean_object* v_nondep_1890_, lean_object* v_kind_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_){
_start:
{
uint8_t v_nondep_boxed_1899_; uint8_t v_kind_boxed_1900_; lean_object* v_res_1901_; 
v_nondep_boxed_1899_ = lean_unbox(v_nondep_1890_);
v_kind_boxed_1900_ = lean_unbox(v_kind_1891_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1(v_00_u03b1_1885_, v_name_1886_, v_type_1887_, v_val_1888_, v_k_1889_, v_nondep_boxed_1899_, v_kind_boxed_1900_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_);
v_res_1901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1901_, 0, _res.v0);
}
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec_ref(v___y_1892_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0(lean_object* v_xs_1902_, size_t v_sz_1903_, size_t v_i_1904_, lean_object* v_bs_1905_){
_start:
{
uint8_t v___x_1906_; 
v___x_1906_ = lean_usize_dec_lt(v_i_1904_, v_sz_1903_);
if (v___x_1906_ == 0)
{
return v_bs_1905_;
}
else
{
lean_object* v___x_1907_; lean_object* v_v_1908_; lean_object* v___x_1909_; lean_object* v_bs_x27_1910_; lean_object* v___x_1911_; size_t v___x_1912_; size_t v___x_1913_; lean_object* v___x_1914_; 
v___x_1907_ = l_Lean_instInhabitedExpr;
v_v_1908_ = lean_array_uget(v_bs_1905_, v_i_1904_);
v___x_1909_ = lean_unsigned_to_nat(0u);
v_bs_x27_1910_ = lean_array_uset(v_bs_1905_, v_i_1904_, v___x_1909_);
v___x_1911_ = lean_array_get_borrowed(v___x_1907_, v_xs_1902_, v_v_1908_);
lean_dec(v_v_1908_);
v___x_1912_ = ((size_t)1ULL);
v___x_1913_ = lean_usize_add(v_i_1904_, v___x_1912_);
lean_inc(v___x_1911_);
v___x_1914_ = lean_array_uset(v_bs_x27_1910_, v_i_1904_, v___x_1911_);
v_i_1904_ = v___x_1913_;
v_bs_1905_ = v___x_1914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0___boxed(lean_object* v_xs_1916_, lean_object* v_sz_1917_, lean_object* v_i_1918_, lean_object* v_bs_1919_){
_start:
{
size_t v_sz_boxed_1920_; size_t v_i_boxed_1921_; lean_object* v_res_1922_; 
v_sz_boxed_1920_ = lean_unbox_usize(v_sz_1917_);
lean_dec(v_sz_1917_);
v_i_boxed_1921_ = lean_unbox_usize(v_i_1918_);
lean_dec(v_i_1918_);
v_res_1922_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0(v_xs_1916_, v_sz_boxed_1920_, v_i_boxed_1921_, v_bs_1919_);
lean_dec_ref(v_xs_1916_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0___boxed(lean_object* v_xs_1923_, lean_object* v_i_1924_, lean_object* v_varDeps_1925_, lean_object* v_args_1926_, lean_object* v_body_1927_, lean_object* v_x_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_){
_start:
{
lean_object* v_res_1936_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0(v_xs_1923_, v_i_1924_, v_varDeps_1925_, v_args_1926_, v_body_1927_, v_x_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_);
v_res_1936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1936_, 0, _res.v0);
}
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v_i_1924_);
return v_res_1936_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1938_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2));
v___x_1939_ = lean_unsigned_to_nat(30u);
v___x_1940_ = lean_unsigned_to_nat(254u);
v___x_1941_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__0));
v___x_1942_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1));
v___x_1943_ = l_mkPanicMessageWithDecl(v___x_1942_, v___x_1941_, v___x_1940_, v___x_1939_, v___x_1938_);
return v___x_1943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(lean_object* v_varDeps_1944_, lean_object* v_args_1945_, lean_object* v_f_1946_, lean_object* v_xs_1947_, lean_object* v_i_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v___x_1956_; uint8_t v___x_1957_; 
v___x_1956_ = lean_array_get_size(v_args_1945_);
v___x_1957_ = lean_nat_dec_lt(v_i_1948_, v___x_1956_);
if (v___x_1957_ == 0)
{
lean_object* v___y_1958_; uint8_t v___y_1959_; 
lean_dec(v_i_1948_);
lean_dec_ref(v_args_1945_);
lean_inc_ref(v_xs_1947_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps(v_f_1946_, v_xs_1947_, v_varDeps_1944_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
v___y_1958_ = _res.v0;
v___y_1959_ = _res.v1;
}
if (v___y_1959_ == 0)
{
uint8_t v___x_1960_; lean_object* v___y_1961_; uint8_t v___y_1962_; 
v___x_1960_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_xs_1947_, v___y_1958_, v___x_1957_, v___x_1957_, v___x_1960_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
v___y_1961_ = _res.v0;
v___y_1962_ = _res.v1;
}
lean_dec_ref(v_xs_1947_);
if (v___y_1962_ == 0)
{
return l_Lean_Meta_Sym_shareCommonInc(v___y_1961_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
}
else
{
struct lean_results_1 _res = {v___y_1961_, v___y_1962_};
return _res;
}
}
else
{
lean_dec_ref(v_xs_1947_);
struct lean_results_1 _res = {v___y_1958_, v___y_1959_};
return _res;
}
}
else
{
if (lean_ptr_tag(v_f_1946_) == 6)
{
lean_object* v_binderName_1965_; lean_object* v_binderType_1966_; lean_object* v_body_1967_; lean_object* v___f_1968_; lean_object* v_varPos_1969_; size_t v_sz_1970_; size_t v___x_1971_; lean_object* v_ys_1972_; lean_object* v___x_1973_; lean_object* v_type_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___y_1977_; uint8_t v___y_1978_; 
v_binderName_1965_ = lean_ctor_get(v_f_1946_, 0);
lean_inc(v_binderName_1965_);
v_binderType_1966_ = lean_ctor_get(v_f_1946_, 1);
lean_inc_ref(v_binderType_1966_);
v_body_1967_ = lean_ctor_get(v_f_1946_, 2);
lean_inc_ref(v_body_1967_);
lean_dec_ref_known(v_f_1946_, 3);
lean_inc_ref(v_args_1945_);
lean_inc_ref(v_varDeps_1944_);
lean_inc(v_i_1948_);
lean_inc_ref(v_xs_1947_);
v___f_1968_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0___boxed), 13, 5);
lean_closure_set(v___f_1968_, 0, v_xs_1947_);
lean_closure_set(v___f_1968_, 1, v_i_1948_);
lean_closure_set(v___f_1968_, 2, v_varDeps_1944_);
lean_closure_set(v___f_1968_, 3, v_args_1945_);
lean_closure_set(v___f_1968_, 4, v_body_1967_);
v_varPos_1969_ = lean_array_fget(v_varDeps_1944_, v_i_1948_);
lean_dec_ref(v_varDeps_1944_);
v_sz_1970_ = lean_array_size(v_varPos_1969_);
v___x_1971_ = ((size_t)0ULL);
lean_inc(v_varPos_1969_);
v_ys_1972_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__0(v_xs_1947_, v_sz_1970_, v___x_1971_, v_varPos_1969_);
lean_dec_ref(v_xs_1947_);
v___x_1973_ = lean_array_get_size(v_varPos_1969_);
lean_dec(v_varPos_1969_);
v_type_1974_ = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_consumeForallN(v_binderType_1966_, v___x_1973_);
v___x_1975_ = lean_array_fget(v_args_1945_, v_i_1948_);
lean_dec(v_i_1948_);
lean_dec_ref(v_args_1945_);
v___x_1976_ = l_Lean_Expr_beta(v___x_1975_, v_ys_1972_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1976_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
uint8_t v___x_1979_; 
v___x_1979_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go_spec__1___redArg(v_binderName_1965_, v_type_1974_, v___y_1977_, v___f_1968_, v___x_1957_, v___x_1979_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
}
else
{
lean_dec_ref(v_type_1974_);
lean_dec_ref(v___f_1968_);
lean_dec(v_binderName_1965_);
struct lean_results_1 _res = {v___y_1977_, v___y_1978_};
return _res;
}
}
else
{
lean_object* v___x_1982_; 
lean_dec(v_i_1948_);
lean_dec_ref(v_xs_1947_);
lean_dec_ref(v_f_1946_);
lean_dec_ref(v_args_1945_);
lean_dec_ref(v_varDeps_1944_);
v___x_1982_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(v___x_1982_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___lam__0(lean_object* v_xs_1985_, lean_object* v_i_1986_, lean_object* v_varDeps_1987_, lean_object* v_args_1988_, lean_object* v_body_1989_, lean_object* v_x_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v___y_1998_; uint8_t v___y_1999_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_x_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
if (v___y_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2000_ = lean_array_push(v_xs_1985_, v___y_1998_);
v___x_2001_ = lean_unsigned_to_nat(1u);
v___x_2002_ = lean_nat_add(v_i_1986_, v___x_2001_);
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(v_varDeps_1987_, v_args_1988_, v_body_1989_, v___x_2000_, v___x_2002_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
}
else
{
lean_dec_ref(v_body_1989_);
lean_dec_ref(v_args_1988_);
lean_dec_ref(v_varDeps_1987_);
lean_dec_ref(v_xs_1985_);
struct lean_results_1 _res = {v___y_1998_, v___y_1999_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg___boxed(lean_object* v_varDeps_2005_, lean_object* v_args_2006_, lean_object* v_f_2007_, lean_object* v_xs_2008_, lean_object* v_i_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(v_varDeps_2005_, v_args_2006_, v_f_2007_, v_xs_2008_, v_i_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go(lean_object* v_varDeps_2018_, lean_object* v_args_2019_, lean_object* v___h_2020_, lean_object* v_f_2021_, lean_object* v_xs_2022_, lean_object* v_i_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(v_varDeps_2018_, v_args_2019_, v_f_2021_, v_xs_2022_, v_i_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___boxed(lean_object* v_varDeps_2033_, lean_object* v_args_2034_, lean_object* v___h_2035_, lean_object* v_f_2036_, lean_object* v_xs_2037_, lean_object* v_i_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go(v_varDeps_2033_, v_args_2034_, v___h_2035_, v_f_2036_, v_xs_2037_, v_i_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_);
v_res_2046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2046_, 0, _res.v0);
}
lean_dec(v_a_2044_);
lean_dec_ref(v_a_2043_);
lean_dec(v_a_2042_);
lean_dec_ref(v_a_2041_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
return v_res_2046_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2048_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2));
v___x_2049_ = lean_unsigned_to_nat(40u);
v___x_2050_ = lean_unsigned_to_nat(251u);
v___x_2051_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__0));
v___x_2052_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1));
v___x_2053_ = l_mkPanicMessageWithDecl(v___x_2052_, v___x_2051_, v___x_2050_, v___x_2049_, v___x_2048_);
return v___x_2053_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave(lean_object* v_e_2054_, lean_object* v_varDeps_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_f_2064_; lean_object* v_args_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v___x_2082_; uint8_t v___x_2083_; 
v___x_2082_ = l_Lean_Expr_getAppFn(v_e_2054_);
v___x_2083_ = l_Lean_Expr_isApp(v_e_2054_);
if (v___x_2083_ == 0)
{
lean_object* v___x_2084_; 
v___x_2084_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_toBetaApp___closed__0));
v_f_2064_ = v___x_2082_;
v_args_2065_ = v___x_2084_;
v___y_2066_ = v_a_2056_;
v___y_2067_ = v_a_2057_;
v___y_2068_ = v_a_2058_;
v___y_2069_ = v_a_2059_;
v___y_2070_ = v_a_2060_;
v___y_2071_ = v_a_2061_;
goto v___jp_2063_;
}
else
{
lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2085_ = l_Lean_Expr_getAppNumArgs(v_e_2054_);
v___x_2086_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2085_, v_e_2054_);
lean_dec(v___x_2085_);
v_f_2064_ = v___x_2082_;
v_args_2065_ = v___x_2086_;
v___y_2066_ = v_a_2056_;
v___y_2067_ = v_a_2057_;
v___y_2068_ = v_a_2058_;
v___y_2069_ = v_a_2059_;
v___y_2070_ = v_a_2060_;
v___y_2071_ = v_a_2061_;
goto v___jp_2063_;
}
v___jp_2063_:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v___x_2072_ = lean_array_get_size(v_args_2065_);
v___x_2073_ = lean_array_get_size(v_varDeps_2055_);
v___x_2074_ = lean_nat_dec_eq(v___x_2072_, v___x_2073_);
if (v___x_2074_ == 0)
{
lean_object* v___x_2075_; 
lean_dec_ref(v_args_2065_);
lean_dec_ref(v_f_2064_);
lean_dec_ref(v_varDeps_2055_);
v___x_2075_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___closed__1);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__3(v___x_2075_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
}
else
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2078_ = lean_unsigned_to_nat(0u);
v___x_2079_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_toBetaApp___closed__0));
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave_go___redArg(v_varDeps_2055_, v_args_2065_, v_f_2064_, v___x_2079_, v___x_2078_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave___boxed(lean_object* v_e_2087_, lean_object* v_varDeps_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
lean_object* v_res_2096_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave(v_e_2087_, v_varDeps_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
v_res_2096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2096_, 0, _res.v0);
}
lean_dec(v_a_2094_);
lean_dec_ref(v_a_2093_);
lean_dec(v_a_2092_);
lean_dec_ref(v_a_2091_);
lean_dec(v_a_2090_);
lean_dec_ref(v_a_2089_);
lean_dec_ref(v_e_2087_);
return v_res_2096_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg(lean_object* v_argUnivs_2097_, lean_object* v_a_2098_){
_start:
{
lean_object* v_snd_2100_; lean_object* v_fst_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2135_; 
v_snd_2100_ = lean_ctor_get(v_a_2098_, 1);
v_fst_2101_ = lean_ctor_get(v_a_2098_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_a_2098_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2103_ = v_a_2098_;
v_isShared_2104_ = v_isSharedCheck_2135_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_snd_2100_);
lean_inc(v_fst_2101_);
lean_dec(v_a_2098_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2135_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v_fst_2105_; lean_object* v_snd_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2134_; 
v_fst_2105_ = lean_ctor_get(v_snd_2100_, 0);
v_snd_2106_ = lean_ctor_get(v_snd_2100_, 1);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_snd_2100_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2108_ = v_snd_2100_;
v_isShared_2109_ = v_isSharedCheck_2134_;
goto v_resetjp_2107_;
}
else
{
lean_inc(v_snd_2106_);
lean_inc(v_fst_2105_);
lean_dec(v_snd_2100_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2134_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = lean_unsigned_to_nat(0u);
v___x_2111_ = lean_nat_dec_lt(v___x_2110_, v_fst_2105_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2113_; 
if (v_isShared_2109_ == 0)
{
v___x_2113_ = v___x_2108_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_fst_2105_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_snd_2106_);
v___x_2113_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
lean_object* v___x_2115_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 1, v___x_2113_);
v___x_2115_ = v___x_2103_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_fst_2101_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v___x_2113_);
v___x_2115_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
uint8_t v_tag_2116_; 
v_tag_2116_ = 0;
struct lean_results_1 _res = {v___x_2115_, v_tag_2116_};
return _res;
}
}
}
else
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2127_; 
v___x_2119_ = lean_box(0);
v___x_2120_ = lean_unsigned_to_nat(1u);
v___x_2121_ = lean_nat_sub(v_fst_2105_, v___x_2120_);
lean_dec(v_fst_2105_);
v___x_2122_ = lean_array_get_borrowed(v___x_2119_, v_argUnivs_2097_, v___x_2121_);
lean_inc(v___x_2122_);
v___x_2123_ = l_Lean_mkLevelIMax_x27(v___x_2122_, v_fst_2101_);
v___x_2124_ = l_Lean_Level_normalize(v___x_2123_);
lean_dec(v___x_2123_);
lean_inc(v___x_2124_);
v___x_2125_ = lean_array_push(v_snd_2106_, v___x_2124_);
if (v_isShared_2109_ == 0)
{
lean_ctor_set(v___x_2108_, 1, v___x_2125_);
lean_ctor_set(v___x_2108_, 0, v___x_2121_);
v___x_2127_ = v___x_2108_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v___x_2125_);
v___x_2127_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
lean_object* v___x_2129_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 1, v___x_2127_);
lean_ctor_set(v___x_2103_, 0, v___x_2124_);
v___x_2129_ = v___x_2103_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v___x_2124_);
lean_ctor_set(v_reuseFailAlloc_2132_, 1, v___x_2127_);
v___x_2129_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
v_a_2098_ = v___x_2129_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg___boxed(lean_object* v_argUnivs_2136_, lean_object* v_a_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v_res_2139_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg(v_argUnivs_2136_, v_a_2137_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
lean_dec_ref(v_argUnivs_2136_);
return v_res_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go(lean_object* v_type_2142_, lean_object* v_argUnivs_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_){
_start:
{
if (lean_ptr_tag(v_type_2142_) == 7)
{
lean_object* v_binderType_2151_; lean_object* v_body_2152_; lean_object* v___y_2153_; uint8_t v___y_2154_; 
v_binderType_2151_ = lean_ctor_get(v_type_2142_, 1);
lean_inc_ref(v_binderType_2151_);
v_body_2152_ = lean_ctor_get(v_type_2142_, 2);
lean_inc_ref(v_body_2152_);
lean_dec_ref_known(v_type_2142_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2151_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
v___y_2153_ = _res.v0;
v___y_2154_ = _res.v1;
}
if (v___y_2154_ == 0)
{
lean_object* v___x_2155_; 
v___x_2155_ = lean_array_push(v_argUnivs_2143_, v___y_2153_);
v_type_2142_ = v_body_2152_;
v_argUnivs_2143_ = v___x_2155_;
goto _start;
}
else
{
uint8_t v_tag_2158_; 
lean_dec_ref(v_body_2152_);
lean_dec_ref(v_argUnivs_2143_);
v_tag_2158_ = 1;
struct lean_results_1 _res = {v___y_2153_, v_tag_2158_};
return _res;
}
}
else
{
lean_object* v___y_2159_; uint8_t v___y_2160_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_type_2142_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
v___y_2159_ = _res.v0;
v___y_2160_ = _res.v1;
}
if (v___y_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___y_2165_; uint8_t v___y_2166_; 
v___x_2161_ = lean_array_get_size(v_argUnivs_2143_);
v___x_2162_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___closed__0));
v___x_2163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2161_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
v___x_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___y_2159_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg(v_argUnivs_2143_, v___x_2164_);
v___y_2165_ = _res.v0;
v___y_2166_ = _res.v1;
}
if (v___y_2166_ == 0)
{
lean_object* v_snd_2167_; lean_object* v_snd_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2177_; 
v_snd_2167_ = lean_ctor_get(v___y_2165_, 1);
lean_inc(v_snd_2167_);
lean_dec(v___y_2165_);
v_snd_2168_ = lean_ctor_get(v_snd_2167_, 1);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_snd_2167_);
if (v_isSharedCheck_2177_ == 0)
{
lean_object* v_unused_2178_; 
v_unused_2178_ = lean_ctor_get(v_snd_2167_, 0);
lean_dec(v_unused_2178_);
v___x_2170_ = v_snd_2167_;
v_isShared_2171_ = v_isSharedCheck_2177_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_snd_2168_);
lean_dec(v_snd_2167_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2177_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2172_; lean_object* v___x_2174_; 
v___x_2172_ = l_Array_reverse___redArg(v_snd_2168_);
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 1, v___x_2172_);
lean_ctor_set(v___x_2170_, 0, v_argUnivs_2143_);
v___x_2174_ = v___x_2170_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_argUnivs_2143_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v___x_2172_);
v___x_2174_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
uint8_t v_tag_2175_; 
v_tag_2175_ = 0;
struct lean_results_1 _res = {v___x_2174_, v_tag_2175_};
return _res;
}
}
}
else
{
uint8_t v_tag_2179_; 
lean_dec_ref(v_argUnivs_2143_);
v_tag_2179_ = 1;
struct lean_results_1 _res = {v___y_2165_, v_tag_2179_};
return _res;
}
}
else
{
uint8_t v_tag_2180_; 
lean_dec_ref(v_argUnivs_2143_);
v_tag_2180_ = 1;
struct lean_results_1 _res = {v___y_2159_, v_tag_2180_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___boxed(lean_object* v_type_2181_, lean_object* v_argUnivs_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v_res_2190_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go(v_type_2181_, v_argUnivs_2182_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_);
v_res_2190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2190_, 0, _res.v0);
}
lean_dec(v_a_2188_);
lean_dec_ref(v_a_2187_);
lean_dec(v_a_2186_);
lean_dec_ref(v_a_2185_);
lean_dec(v_a_2184_);
lean_dec_ref(v_a_2183_);
return v_res_2190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0(lean_object* v_argUnivs_2191_, lean_object* v_inst_2192_, lean_object* v_a_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___redArg(v_argUnivs_2191_, v_a_2193_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0___boxed(lean_object* v_argUnivs_2203_, lean_object* v_inst_2204_, lean_object* v_a_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_res_2213_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go_spec__0(v_argUnivs_2203_, v_inst_2204_, v_a_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v_res_2213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2213_, 0, _res.v0);
}
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
lean_dec_ref(v_argUnivs_2203_);
return v_res_2213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs(lean_object* v_fType_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v___x_2222_; 
v___x_2222_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go___closed__0));
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs_go(v_fType_2214_, v___x_2222_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs___boxed(lean_object* v_fType_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
lean_object* v_res_2233_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs(v_fType_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_);
v_res_2233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2233_, 0, _res.v0);
}
lean_dec(v_a_2231_);
lean_dec_ref(v_a_2230_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_a_2227_);
lean_dec_ref(v_a_2226_);
return v_res_2233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(lean_object* v_fnUnivs_2234_, lean_object* v_argUnivs_2235_, lean_object* v_declName_2236_, lean_object* v_fType_2237_, lean_object* v_i_2238_){
_start:
{
lean_object* v___x_2240_; lean_object* v_00_u03b1_2241_; lean_object* v_00_u03b2_2242_; lean_object* v_u_2243_; lean_object* v_v_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; uint8_t v_tag_2250_; 
v___x_2240_ = lean_box(0);
v_00_u03b1_2241_ = l_Lean_Expr_bindingDomain_x21(v_fType_2237_);
v_00_u03b2_2242_ = l_Lean_Expr_bindingBody_x21(v_fType_2237_);
v_u_2243_ = lean_array_get_borrowed(v___x_2240_, v_argUnivs_2235_, v_i_2238_);
v_v_2244_ = lean_array_get_borrowed(v___x_2240_, v_fnUnivs_2234_, v_i_2238_);
v___x_2245_ = lean_box(0);
lean_inc(v_v_2244_);
v___x_2246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2246_, 0, v_v_2244_);
lean_ctor_set(v___x_2246_, 1, v___x_2245_);
lean_inc(v_u_2243_);
v___x_2247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2247_, 0, v_u_2243_);
lean_ctor_set(v___x_2247_, 1, v___x_2246_);
v___x_2248_ = l_Lean_mkConst(v_declName_2236_, v___x_2247_);
v___x_2249_ = l_Lean_mkAppB(v___x_2248_, v_00_u03b1_2241_, v_00_u03b2_2242_);
v_tag_2250_ = 0;
struct lean_results_1 _res = {v___x_2249_, v_tag_2250_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg___boxed(lean_object* v_fnUnivs_2251_, lean_object* v_argUnivs_2252_, lean_object* v_declName_2253_, lean_object* v_fType_2254_, lean_object* v_i_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(v_fnUnivs_2251_, v_argUnivs_2252_, v_declName_2253_, v_fType_2254_, v_i_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v_i_2255_);
lean_dec_ref(v_fType_2254_);
lean_dec_ref(v_argUnivs_2252_);
lean_dec_ref(v_fnUnivs_2251_);
return v_res_2257_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix(lean_object* v_fnUnivs_2258_, lean_object* v_argUnivs_2259_, lean_object* v_declName_2260_, lean_object* v_fType_2261_, lean_object* v_i_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(v_fnUnivs_2258_, v_argUnivs_2259_, v_declName_2260_, v_fType_2261_, v_i_2262_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___boxed(lean_object* v_fnUnivs_2272_, lean_object* v_argUnivs_2273_, lean_object* v_declName_2274_, lean_object* v_fType_2275_, lean_object* v_i_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v_res_2284_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix(v_fnUnivs_2272_, v_argUnivs_2273_, v_declName_2274_, v_fType_2275_, v_i_2276_, v_a_2277_, v_a_2278_, v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_);
v_res_2284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2284_, 0, _res.v0);
}
lean_dec(v_a_2282_);
lean_dec_ref(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
lean_dec(v_a_2278_);
lean_dec_ref(v_a_2277_);
lean_dec(v_i_2276_);
lean_dec_ref(v_fType_2275_);
lean_dec_ref(v_argUnivs_2273_);
lean_dec_ref(v_fnUnivs_2272_);
return v_res_2284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(lean_object* v_f_2285_, lean_object* v_a_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
lean_object* v___y_2295_; lean_object* v___x_2299_; uint8_t v_debug_2300_; 
v___x_2299_ = lean_st_ref_get(v___y_2288_);
v_debug_2300_ = lean_ctor_get_uint8(v___x_2299_, sizeof(void*)*13);
lean_dec(v___x_2299_);
if (v_debug_2300_ == 0)
{
v___y_2295_ = v___y_2288_;
goto v___jp_2294_;
}
else
{
lean_object* v___y_2301_; uint8_t v___y_2302_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_2285_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
if (v___y_2302_ == 0)
{
lean_object* v___y_2303_; uint8_t v___y_2304_; 
lean_dec(v___y_2301_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
v___y_2303_ = _res.v0;
v___y_2304_ = _res.v1;
}
if (v___y_2304_ == 0)
{
lean_dec(v___y_2303_);
v___y_2295_ = v___y_2288_;
goto v___jp_2294_;
}
else
{
uint8_t v_tag_2305_; 
lean_dec_ref(v_a_2286_);
lean_dec_ref(v_f_2285_);
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2303_, v_tag_2305_};
return _res;
}
}
else
{
uint8_t v_tag_2306_; 
lean_dec_ref(v_a_2286_);
lean_dec_ref(v_f_2285_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2306_};
return _res;
}
}
v___jp_2294_:
{
lean_object* v___x_2296_; 
v___x_2296_ = l_Lean_Expr_app___override(v_f_2285_, v_a_2286_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2296_, v___y_2295_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg___boxed(lean_object* v_f_2307_, lean_object* v_a_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v_res_2316_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(v_f_2307_, v_a_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_);
v_res_2316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2316_, 0, _res.v0);
}
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec_ref(v___y_2311_);
lean_dec(v___y_2310_);
lean_dec_ref(v___y_2309_);
return v_res_2316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0(lean_object* v_f_2317_, lean_object* v_a_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(v_f_2317_, v_a_2318_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___boxed(lean_object* v_f_2331_, lean_object* v_a_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_){
_start:
{
lean_object* v_res_2343_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0(v_f_2331_, v_a_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_);
v_res_2343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2343_, 0, _res.v0);
}
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
return v_res_2343_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2344_; 
v___x_2344_ = l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
return v___x_2344_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1(lean_object* v_msg_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_13421__overap_2357_; lean_object* v___x_2358_; 
v___x_2356_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___closed__0);
v___x_13421__overap_2357_ = lean_panic_fn_borrowed(v___x_2356_, v_msg_2345_);
lean_inc(v___y_2354_);
lean_inc_ref(v___y_2353_);
lean_inc(v___y_2352_);
lean_inc_ref(v___y_2351_);
lean_inc(v___y_2350_);
lean_inc_ref(v___y_2349_);
lean_inc(v___y_2348_);
lean_inc_ref(v___y_2347_);
lean_inc(v___y_2346_);
v___x_2358_ = lean_apply_10(v___x_13421__overap_2357_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2358_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2358_);
lean_dec_ref(v___x_2358_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1___boxed(lean_object* v_msg_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
lean_object* v_res_2370_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1(v_msg_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
v_res_2370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2370_, 0, _res.v0);
}
lean_dec(v___y_2368_);
lean_dec_ref(v___y_2367_);
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v___y_2362_);
lean_dec_ref(v___y_2361_);
lean_dec(v___y_2360_);
return v_res_2370_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7(void){
_start:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; 
v___x_2381_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2___closed__2));
v___x_2382_ = lean_unsigned_to_nat(11u);
v___x_2383_ = lean_unsigned_to_nat(346u);
v___x_2384_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__6));
v___x_2385_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_elimAuxApps_spec__2_spec__2___closed__1));
v___x_2386_ = l_mkPanicMessageWithDecl(v___x_2385_, v___x_2384_, v___x_2383_, v___x_2382_, v___x_2381_);
return v___x_2386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go(lean_object* v_fType_2387_, lean_object* v_fnUnivs_2388_, lean_object* v_argUnivs_2389_, lean_object* v_simpBody_2390_, lean_object* v_e_2391_, lean_object* v_i_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_){
_start:
{
switch(lean_ptr_tag(v_e_2391_))
{
case 5:
{
lean_object* v_fn_2403_; lean_object* v_arg_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___y_2407_; uint8_t v___y_2408_; 
v_fn_2403_ = lean_ctor_get(v_e_2391_, 0);
lean_inc_ref_n(v_fn_2403_, 2);
v_arg_2404_ = lean_ctor_get(v_e_2391_, 1);
lean_inc_ref(v_arg_2404_);
lean_dec_ref_known(v_e_2391_, 2);
v___x_2405_ = lean_unsigned_to_nat(1u);
v___x_2406_ = lean_nat_sub(v_i_2392_, v___x_2405_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go(v_fType_2387_, v_fnUnivs_2388_, v_argUnivs_2389_, v_simpBody_2390_, v_fn_2403_, v___x_2406_, v_a_2393_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
lean_dec(v___x_2406_);
if (v___y_2408_ == 0)
{
lean_object* v_fst_2409_; lean_object* v_snd_2410_; lean_object* v___x_2412_; uint8_t v_isShared_2413_; uint8_t v_isSharedCheck_2495_; 
v_fst_2409_ = lean_ctor_get(v___y_2407_, 0);
v_snd_2410_ = lean_ctor_get(v___y_2407_, 1);
v_isSharedCheck_2495_ = !lean_is_exclusive(v___y_2407_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2412_ = v___y_2407_;
v_isShared_2413_ = v_isSharedCheck_2495_;
goto v_resetjp_2411_;
}
else
{
lean_inc(v_snd_2410_);
lean_inc(v_fst_2409_);
lean_dec(v___y_2407_);
v___x_2412_ = lean_box(0);
v_isShared_2413_ = v_isSharedCheck_2495_;
goto v_resetjp_2411_;
}
v_resetjp_2411_:
{
lean_object* v_r_2415_; lean_object* v___x_2421_; 
lean_inc_ref(v_arg_2404_);
v___x_2421_ = lean_sym_simp(v_arg_2404_, v_a_2393_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
if (lean_ptr_tag(v___x_2421_) == 0)
{
lean_object* v_a_2422_; uint8_t v___y_2424_; 
v_a_2422_ = lean_ctor_get(v___x_2421_, 0);
lean_inc(v_a_2422_);
lean_dec_ref_known(v___x_2421_, 1);
if (lean_obj_tag(v_fst_2409_) == 0)
{
if (lean_obj_tag(v_a_2422_) == 0)
{
uint8_t v_contextDependent_2426_; 
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
v_contextDependent_2426_ = lean_ctor_get_uint8(v_fst_2409_, 1);
lean_dec_ref_known(v_fst_2409_, 0);
if (v_contextDependent_2426_ == 0)
{
uint8_t v_contextDependent_2427_; 
v_contextDependent_2427_ = lean_ctor_get_uint8(v_a_2422_, 1);
lean_dec_ref_known(v_a_2422_, 0);
v___y_2424_ = v_contextDependent_2427_;
goto v___jp_2423_;
}
else
{
lean_dec_ref_known(v_a_2422_, 0);
v___y_2424_ = v_contextDependent_2426_;
goto v___jp_2423_;
}
}
else
{
uint8_t v_contextDependent_2428_; lean_object* v_e_x27_2429_; lean_object* v_proof_2430_; uint8_t v_contextDependent_2431_; lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2448_; 
v_contextDependent_2428_ = lean_ctor_get_uint8(v_fst_2409_, 1);
lean_dec_ref_known(v_fst_2409_, 0);
v_e_x27_2429_ = lean_ctor_get(v_a_2422_, 0);
v_proof_2430_ = lean_ctor_get(v_a_2422_, 1);
v_contextDependent_2431_ = lean_ctor_get_uint8(v_a_2422_, sizeof(void*)*2 + 1);
v_isSharedCheck_2448_ = !lean_is_exclusive(v_a_2422_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2433_ = v_a_2422_;
v_isShared_2434_ = v_isSharedCheck_2448_;
goto v_resetjp_2432_;
}
else
{
lean_inc(v_proof_2430_);
lean_inc(v_e_x27_2429_);
lean_dec(v_a_2422_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2448_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v___y_2435_; uint8_t v___y_2436_; 
lean_inc_ref(v_e_x27_2429_);
lean_inc_ref(v_fn_2403_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(v_fn_2403_, v_e_x27_2429_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v___y_2435_ = _res.v0;
v___y_2436_ = _res.v1;
}
if (v___y_2436_ == 0)
{
lean_object* v___x_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; lean_object* v___x_2440_; uint8_t v___x_2441_; uint8_t v___y_2443_; 
v___x_2437_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(v_fnUnivs_2388_, v_argUnivs_2389_, v___x_2437_, v_snd_2410_, v_i_2392_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
v___x_2440_ = l_Lean_mkApp4(v___y_2438_, v_arg_2404_, v_e_x27_2429_, v_fn_2403_, v_proof_2430_);
v___x_2441_ = 0;
if (v_contextDependent_2428_ == 0)
{
v___y_2443_ = v_contextDependent_2431_;
goto v___jp_2442_;
}
else
{
v___y_2443_ = v_contextDependent_2428_;
goto v___jp_2442_;
}
v___jp_2442_:
{
lean_object* v___x_2445_; 
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 1, v___x_2440_);
lean_ctor_set(v___x_2433_, 0, v___y_2435_);
v___x_2445_ = v___x_2433_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v___y_2435_);
lean_ctor_set(v_reuseFailAlloc_2446_, 1, v___x_2440_);
v___x_2445_ = v_reuseFailAlloc_2446_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
lean_ctor_set_uint8(v___x_2445_, sizeof(void*)*2, v___x_2441_);
lean_ctor_set_uint8(v___x_2445_, sizeof(void*)*2 + 1, v___y_2443_);
v_r_2415_ = v___x_2445_;
goto v___jp_2414_;
}
}
}
else
{
uint8_t v_tag_2447_; 
lean_del_object(v___x_2433_);
lean_dec_ref(v_proof_2430_);
lean_dec_ref(v_e_x27_2429_);
lean_del_object(v___x_2412_);
lean_dec(v_snd_2410_);
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
v_tag_2447_ = 1;
struct lean_results_1 _res = {v___y_2435_, v_tag_2447_};
return _res;
}
}
}
}
else
{
if (lean_obj_tag(v_a_2422_) == 0)
{
lean_object* v_e_x27_2449_; lean_object* v_proof_2450_; uint8_t v_contextDependent_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2469_; 
v_e_x27_2449_ = lean_ctor_get(v_fst_2409_, 0);
v_proof_2450_ = lean_ctor_get(v_fst_2409_, 1);
v_contextDependent_2451_ = lean_ctor_get_uint8(v_fst_2409_, sizeof(void*)*2 + 1);
v_isSharedCheck_2469_ = !lean_is_exclusive(v_fst_2409_);
if (v_isSharedCheck_2469_ == 0)
{
v___x_2453_ = v_fst_2409_;
v_isShared_2454_ = v_isSharedCheck_2469_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_proof_2450_);
lean_inc(v_e_x27_2449_);
lean_dec(v_fst_2409_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2469_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
uint8_t v_contextDependent_2455_; lean_object* v___y_2456_; uint8_t v___y_2457_; 
v_contextDependent_2455_ = lean_ctor_get_uint8(v_a_2422_, 1);
lean_dec_ref_known(v_a_2422_, 0);
lean_inc_ref(v_arg_2404_);
lean_inc_ref(v_e_x27_2449_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(v_e_x27_2449_, v_arg_2404_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
if (v___y_2457_ == 0)
{
lean_object* v___x_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; lean_object* v___x_2461_; uint8_t v___x_2462_; uint8_t v___y_2464_; 
v___x_2458_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(v_fnUnivs_2388_, v_argUnivs_2389_, v___x_2458_, v_snd_2410_, v_i_2392_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
v___x_2461_ = l_Lean_mkApp4(v___y_2459_, v_fn_2403_, v_e_x27_2449_, v_proof_2450_, v_arg_2404_);
v___x_2462_ = 0;
if (v_contextDependent_2451_ == 0)
{
v___y_2464_ = v_contextDependent_2455_;
goto v___jp_2463_;
}
else
{
v___y_2464_ = v_contextDependent_2451_;
goto v___jp_2463_;
}
v___jp_2463_:
{
lean_object* v___x_2466_; 
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v___x_2461_);
lean_ctor_set(v___x_2453_, 0, v___y_2456_);
v___x_2466_ = v___x_2453_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v___y_2456_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v___x_2461_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
lean_ctor_set_uint8(v___x_2466_, sizeof(void*)*2, v___x_2462_);
lean_ctor_set_uint8(v___x_2466_, sizeof(void*)*2 + 1, v___y_2464_);
v_r_2415_ = v___x_2466_;
goto v___jp_2414_;
}
}
}
else
{
uint8_t v_tag_2468_; 
lean_del_object(v___x_2453_);
lean_dec_ref(v_proof_2450_);
lean_dec_ref(v_e_x27_2449_);
lean_del_object(v___x_2412_);
lean_dec(v_snd_2410_);
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
v_tag_2468_ = 1;
struct lean_results_1 _res = {v___y_2456_, v_tag_2468_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_2470_; lean_object* v_proof_2471_; uint8_t v_contextDependent_2472_; lean_object* v_e_x27_2473_; lean_object* v_proof_2474_; uint8_t v_contextDependent_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2492_; 
v_e_x27_2470_ = lean_ctor_get(v_fst_2409_, 0);
lean_inc_ref(v_e_x27_2470_);
v_proof_2471_ = lean_ctor_get(v_fst_2409_, 1);
lean_inc_ref(v_proof_2471_);
v_contextDependent_2472_ = lean_ctor_get_uint8(v_fst_2409_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_fst_2409_, 2);
v_e_x27_2473_ = lean_ctor_get(v_a_2422_, 0);
v_proof_2474_ = lean_ctor_get(v_a_2422_, 1);
v_contextDependent_2475_ = lean_ctor_get_uint8(v_a_2422_, sizeof(void*)*2 + 1);
v_isSharedCheck_2492_ = !lean_is_exclusive(v_a_2422_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2477_ = v_a_2422_;
v_isShared_2478_ = v_isSharedCheck_2492_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_proof_2474_);
lean_inc(v_e_x27_2473_);
lean_dec(v_a_2422_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2492_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v___y_2479_; uint8_t v___y_2480_; 
lean_inc_ref(v_e_x27_2473_);
lean_inc_ref(v_e_x27_2470_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__0___redArg(v_e_x27_2470_, v_e_x27_2473_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v___y_2479_ = _res.v0;
v___y_2480_ = _res.v1;
}
if (v___y_2480_ == 0)
{
lean_object* v___x_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; uint8_t v___y_2487_; 
v___x_2481_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_mkCongrPrefix___redArg(v_fnUnivs_2388_, v_argUnivs_2389_, v___x_2481_, v_snd_2410_, v_i_2392_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
v___x_2484_ = l_Lean_mkApp6(v___y_2482_, v_fn_2403_, v_e_x27_2470_, v_arg_2404_, v_e_x27_2473_, v_proof_2471_, v_proof_2474_);
v___x_2485_ = 0;
if (v_contextDependent_2472_ == 0)
{
v___y_2487_ = v_contextDependent_2475_;
goto v___jp_2486_;
}
else
{
v___y_2487_ = v_contextDependent_2472_;
goto v___jp_2486_;
}
v___jp_2486_:
{
lean_object* v___x_2489_; 
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 1, v___x_2484_);
lean_ctor_set(v___x_2477_, 0, v___y_2479_);
v___x_2489_ = v___x_2477_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v___y_2479_);
lean_ctor_set(v_reuseFailAlloc_2490_, 1, v___x_2484_);
v___x_2489_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*2, v___x_2485_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*2 + 1, v___y_2487_);
v_r_2415_ = v___x_2489_;
goto v___jp_2414_;
}
}
}
else
{
uint8_t v_tag_2491_; 
lean_del_object(v___x_2477_);
lean_dec_ref(v_proof_2474_);
lean_dec_ref(v_e_x27_2473_);
lean_dec_ref(v_proof_2471_);
lean_dec_ref(v_e_x27_2470_);
lean_del_object(v___x_2412_);
lean_dec(v_snd_2410_);
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2479_, v_tag_2491_};
return _res;
}
}
}
}
v___jp_2423_:
{
lean_object* v___x_2425_; 
v___x_2425_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v___y_2424_);
v_r_2415_ = v___x_2425_;
goto v___jp_2414_;
}
}
else
{
lean_object* v_a_2493_; uint8_t v_tag_2494_; 
lean_del_object(v___x_2412_);
lean_dec(v_snd_2410_);
lean_dec(v_fst_2409_);
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
v_a_2493_ = lean_ctor_get(v___x_2421_, 0);
lean_inc(v_a_2493_);
lean_dec_ref_known(v___x_2421_, 1);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v_a_2493_, v_tag_2494_};
return _res;
}
v___jp_2414_:
{
lean_object* v___x_2416_; lean_object* v___x_2418_; 
v___x_2416_ = l_Lean_Expr_bindingBody_x21(v_snd_2410_);
lean_dec(v_snd_2410_);
if (v_isShared_2413_ == 0)
{
lean_ctor_set(v___x_2412_, 1, v___x_2416_);
lean_ctor_set(v___x_2412_, 0, v_r_2415_);
v___x_2418_ = v___x_2412_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_r_2415_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v___x_2416_);
v___x_2418_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
uint8_t v_tag_2419_; 
v_tag_2419_ = 0;
struct lean_results_1 _res = {v___x_2418_, v_tag_2419_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_arg_2404_);
lean_dec_ref(v_fn_2403_);
struct lean_results_1 _res = {v___y_2407_, v___y_2408_};
return _res;
}
}
case 6:
{
lean_object* v___x_2496_; 
lean_inc(v_a_2401_);
lean_inc_ref(v_a_2400_);
lean_inc(v_a_2399_);
lean_inc_ref(v_a_2398_);
lean_inc(v_a_2397_);
lean_inc_ref(v_a_2396_);
lean_inc(v_a_2395_);
lean_inc_ref(v_a_2394_);
lean_inc(v_a_2393_);
v___x_2496_ = lean_apply_11(v_simpBody_2390_, v_e_2391_, v_a_2393_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, lean_box(0));
if (lean_ptr_tag(v___x_2496_) == 0)
{
lean_object* v_a_2497_; lean_object* v___x_2498_; uint8_t v_tag_2499_; 
v_a_2497_ = lean_ctor_get(v___x_2496_, 0);
lean_inc(v_a_2497_);
lean_dec_ref_known(v___x_2496_, 1);
v___x_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2498_, 0, v_a_2497_);
lean_ctor_set(v___x_2498_, 1, v_fType_2387_);
v_tag_2499_ = 0;
struct lean_results_1 _res = {v___x_2498_, v_tag_2499_};
return _res;
}
else
{
lean_object* v_a_2500_; uint8_t v_tag_2501_; 
lean_dec_ref(v_fType_2387_);
v_a_2500_ = lean_ctor_get(v___x_2496_, 0);
lean_inc(v_a_2500_);
lean_dec_ref_known(v___x_2496_, 1);
v_tag_2501_ = 1;
struct lean_results_1 _res = {v_a_2500_, v_tag_2501_};
return _res;
}
}
default: 
{
lean_object* v___x_2502_; 
lean_dec_ref(v_e_2391_);
lean_dec_ref(v_simpBody_2390_);
lean_dec_ref(v_fType_2387_);
v___x_2502_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7, &l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7_once, _init_l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___closed__7);
return l_panic___at___00__private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go_spec__1(v___x_2502_, v_a_2393_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go___boxed(lean_object* v_fType_2505_, lean_object* v_fnUnivs_2506_, lean_object* v_argUnivs_2507_, lean_object* v_simpBody_2508_, lean_object* v_e_2509_, lean_object* v_i_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go(v_fType_2505_, v_fnUnivs_2506_, v_argUnivs_2507_, v_simpBody_2508_, v_e_2509_, v_i_2510_, v_a_2511_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_);
v_res_2521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2521_, 0, _res.v0);
}
lean_dec(v_a_2519_);
lean_dec_ref(v_a_2518_);
lean_dec(v_a_2517_);
lean_dec_ref(v_a_2516_);
lean_dec(v_a_2515_);
lean_dec_ref(v_a_2514_);
lean_dec(v_a_2513_);
lean_dec_ref(v_a_2512_);
lean_dec(v_a_2511_);
lean_dec(v_i_2510_);
lean_dec_ref(v_argUnivs_2507_);
lean_dec_ref(v_fnUnivs_2506_);
return v_res_2521_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp(lean_object* v_e_2522_, lean_object* v_fType_2523_, lean_object* v_fnUnivs_2524_, lean_object* v_argUnivs_2525_, lean_object* v_simpBody_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_){
_start:
{
lean_object* v_numArgs_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v_numArgs_2537_ = lean_array_get_size(v_argUnivs_2525_);
v___x_2538_ = lean_unsigned_to_nat(1u);
v___x_2539_ = lean_nat_sub(v_numArgs_2537_, v___x_2538_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp_go(v_fType_2523_, v_fnUnivs_2524_, v_argUnivs_2525_, v_simpBody_2526_, v_e_2522_, v___x_2539_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
lean_dec(v___x_2539_);
if (v___y_2541_ == 0)
{
lean_object* v_fst_2542_; uint8_t v_tag_2543_; 
v_fst_2542_ = lean_ctor_get(v___y_2540_, 0);
lean_inc(v_fst_2542_);
lean_dec(v___y_2540_);
v_tag_2543_ = 0;
struct lean_results_1 _res = {v_fst_2542_, v_tag_2543_};
return _res;
}
else
{
uint8_t v_tag_2544_; 
v_tag_2544_ = 1;
struct lean_results_1 _res = {v___y_2540_, v_tag_2544_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp___boxed(lean_object* v_e_2545_, lean_object* v_fType_2546_, lean_object* v_fnUnivs_2547_, lean_object* v_argUnivs_2548_, lean_object* v_simpBody_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
lean_object* v_res_2560_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp(v_e_2545_, v_fType_2546_, v_fnUnivs_2547_, v_argUnivs_2548_, v_simpBody_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_);
v_res_2560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2560_, 0, _res.v0);
}
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
lean_dec(v_a_2554_);
lean_dec_ref(v_a_2553_);
lean_dec(v_a_2552_);
lean_dec_ref(v_a_2551_);
lean_dec(v_a_2550_);
lean_dec_ref(v_argUnivs_2548_);
lean_dec_ref(v_fnUnivs_2547_);
return v_res_2560_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore(lean_object* v_e_2565_, lean_object* v_simpBody_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
lean_object* v___y_2577_; uint8_t v___y_2578_; 
lean_inc_ref(v_e_2565_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_toBetaApp(v_e_2565_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_);
v___y_2577_ = _res.v0;
v___y_2578_ = _res.v1;
}
if (v___y_2578_ == 0)
{
lean_object* v_00_u03b1_2579_; lean_object* v_u_2580_; lean_object* v_e_2581_; lean_object* v_h_2582_; lean_object* v_varDeps_2583_; lean_object* v_fType_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v_00_u03b1_2579_ = lean_ctor_get(v___y_2577_, 0);
lean_inc_ref(v_00_u03b1_2579_);
v_u_2580_ = lean_ctor_get(v___y_2577_, 1);
lean_inc(v_u_2580_);
v_e_2581_ = lean_ctor_get(v___y_2577_, 2);
lean_inc_ref(v_e_2581_);
v_h_2582_ = lean_ctor_get(v___y_2577_, 3);
lean_inc_ref(v_h_2582_);
v_varDeps_2583_ = lean_ctor_get(v___y_2577_, 4);
lean_inc_ref(v_varDeps_2583_);
v_fType_2584_ = lean_ctor_get(v___y_2577_, 5);
lean_inc_ref_n(v_fType_2584_, 2);
lean_dec(v___y_2577_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_getUnivs(v_fType_2584_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v_argUnivs_2587_; lean_object* v_fnUnivs_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2630_; 
v_argUnivs_2587_ = lean_ctor_get(v___y_2585_, 0);
v_fnUnivs_2588_ = lean_ctor_get(v___y_2585_, 1);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___y_2585_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2590_ = v___y_2585_;
v_isShared_2591_ = v_isSharedCheck_2630_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_fnUnivs_2588_);
lean_inc(v_argUnivs_2587_);
lean_dec(v___y_2585_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2630_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___y_2592_; uint8_t v___y_2593_; 
lean_inc_ref(v_e_2581_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpBetaApp(v_e_2581_, v_fType_2584_, v_fnUnivs_2588_, v_argUnivs_2587_, v_simpBody_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
lean_dec_ref(v_argUnivs_2587_);
lean_dec_ref(v_fnUnivs_2588_);
if (v___y_2593_ == 0)
{
if (lean_obj_tag(v___y_2592_) == 0)
{
uint8_t v_contextDependent_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; uint8_t v_tag_2597_; 
lean_del_object(v___x_2590_);
lean_dec_ref(v_varDeps_2583_);
lean_dec_ref(v_h_2582_);
lean_dec_ref(v_e_2581_);
lean_dec_ref(v_e_2565_);
v_contextDependent_2594_ = lean_ctor_get_uint8(v___y_2592_, 1);
lean_dec_ref_known(v___y_2592_, 0);
v___x_2595_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_2594_);
v___x_2596_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2595_);
lean_ctor_set(v___x_2596_, 1, v_00_u03b1_2579_);
lean_ctor_set(v___x_2596_, 2, v_u_2580_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___x_2596_, v_tag_2597_};
return _res;
}
else
{
lean_object* v_e_x27_2598_; lean_object* v_proof_2599_; uint8_t v_contextDependent_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2628_; 
v_e_x27_2598_ = lean_ctor_get(v___y_2592_, 0);
v_proof_2599_ = lean_ctor_get(v___y_2592_, 1);
v_contextDependent_2600_ = lean_ctor_get_uint8(v___y_2592_, sizeof(void*)*2 + 1);
v_isSharedCheck_2628_ = !lean_is_exclusive(v___y_2592_);
if (v_isSharedCheck_2628_ == 0)
{
v___x_2602_ = v___y_2592_;
v_isShared_2603_ = v_isSharedCheck_2628_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_proof_2599_);
lean_inc(v_e_x27_2598_);
lean_dec(v___y_2592_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2628_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2607_; 
v___x_2604_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1));
v___x_2605_ = lean_box(0);
lean_inc(v_u_2580_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 1);
lean_ctor_set(v___x_2590_, 1, v___x_2605_);
lean_ctor_set(v___x_2590_, 0, v_u_2580_);
v___x_2607_ = v___x_2590_;
goto v_reusejp_2606_;
}
else
{
lean_object* v_reuseFailAlloc_2627_; 
v_reuseFailAlloc_2627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2627_, 0, v_u_2580_);
lean_ctor_set(v_reuseFailAlloc_2627_, 1, v___x_2605_);
v___x_2607_ = v_reuseFailAlloc_2627_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___y_2610_; uint8_t v___y_2611_; 
lean_inc_ref(v___x_2607_);
v___x_2608_ = l_Lean_mkConst(v___x_2604_, v___x_2607_);
lean_inc_ref(v_e_x27_2598_);
lean_inc_ref(v_e_2565_);
lean_inc_ref(v_00_u03b1_2579_);
lean_inc_ref(v___x_2608_);
v___x_2609_ = l_Lean_mkApp6(v___x_2608_, v_00_u03b1_2579_, v_e_2565_, v_e_2581_, v_e_x27_2598_, v_h_2582_, v_proof_2599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toHave(v_e_x27_2598_, v_varDeps_2583_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
if (v___y_2611_ == 0)
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; uint8_t v___x_2620_; lean_object* v___x_2622_; 
v___x_2612_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__1));
lean_inc_ref(v___x_2607_);
v___x_2613_ = l_Lean_mkConst(v___x_2612_, v___x_2607_);
lean_inc_n(v___y_2610_, 2);
lean_inc_ref_n(v_e_x27_2598_, 2);
lean_inc_ref_n(v_00_u03b1_2579_, 3);
v___x_2614_ = l_Lean_mkApp3(v___x_2613_, v_00_u03b1_2579_, v_e_x27_2598_, v___y_2610_);
v___x_2615_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3));
v___x_2616_ = l_Lean_mkConst(v___x_2615_, v___x_2607_);
v___x_2617_ = l_Lean_mkAppB(v___x_2616_, v_00_u03b1_2579_, v_e_x27_2598_);
v___x_2618_ = l_Lean_Meta_mkExpectedPropHint(v___x_2617_, v___x_2614_);
v___x_2619_ = l_Lean_mkApp6(v___x_2608_, v_00_u03b1_2579_, v_e_2565_, v_e_x27_2598_, v___y_2610_, v___x_2609_, v___x_2618_);
v___x_2620_ = 0;
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 1, v___x_2619_);
lean_ctor_set(v___x_2602_, 0, v___y_2610_);
v___x_2622_ = v___x_2602_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v___y_2610_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v___x_2619_);
lean_ctor_set_uint8(v_reuseFailAlloc_2625_, sizeof(void*)*2 + 1, v_contextDependent_2600_);
v___x_2622_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
lean_object* v___x_2623_; uint8_t v_tag_2624_; 
lean_ctor_set_uint8(v___x_2622_, sizeof(void*)*2, v___x_2620_);
v___x_2623_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2622_);
lean_ctor_set(v___x_2623_, 1, v_00_u03b1_2579_);
lean_ctor_set(v___x_2623_, 2, v_u_2580_);
v_tag_2624_ = 0;
struct lean_results_1 _res = {v___x_2623_, v_tag_2624_};
return _res;
}
}
else
{
uint8_t v_tag_2626_; 
lean_dec_ref(v___x_2609_);
lean_dec_ref(v___x_2608_);
lean_dec_ref(v___x_2607_);
lean_del_object(v___x_2602_);
lean_dec_ref(v_e_x27_2598_);
lean_dec(v_u_2580_);
lean_dec_ref(v_00_u03b1_2579_);
lean_dec_ref(v_e_2565_);
v_tag_2626_ = 1;
struct lean_results_1 _res = {v___y_2610_, v_tag_2626_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2629_; 
lean_del_object(v___x_2590_);
lean_dec_ref(v_varDeps_2583_);
lean_dec_ref(v_h_2582_);
lean_dec_ref(v_e_2581_);
lean_dec(v_u_2580_);
lean_dec_ref(v_00_u03b1_2579_);
lean_dec_ref(v_e_2565_);
v_tag_2629_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2629_};
return _res;
}
}
}
else
{
uint8_t v_tag_2631_; 
lean_dec_ref(v_fType_2584_);
lean_dec_ref(v_varDeps_2583_);
lean_dec_ref(v_h_2582_);
lean_dec_ref(v_e_2581_);
lean_dec(v_u_2580_);
lean_dec_ref(v_00_u03b1_2579_);
lean_dec_ref(v_simpBody_2566_);
lean_dec_ref(v_e_2565_);
v_tag_2631_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2631_};
return _res;
}
}
else
{
uint8_t v_tag_2632_; 
lean_dec_ref(v_simpBody_2566_);
lean_dec_ref(v_e_2565_);
v_tag_2632_ = 1;
struct lean_results_1 _res = {v___y_2577_, v_tag_2632_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___boxed(lean_object* v_e_2633_, lean_object* v_simpBody_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_){
_start:
{
lean_object* v_res_2645_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore(v_e_2633_, v_simpBody_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_);
v_res_2645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2645_, 0, _res.v0);
}
lean_dec(v_a_2643_);
lean_dec_ref(v_a_2642_);
lean_dec(v_a_2641_);
lean_dec_ref(v_a_2640_);
lean_dec(v_a_2639_);
lean_dec_ref(v_a_2638_);
lean_dec(v_a_2637_);
lean_dec_ref(v_a_2636_);
lean_dec(v_a_2635_);
return v_res_2645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpHave(lean_object* v_e_2646_, lean_object* v_simpBody_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_){
_start:
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore(v_e_2646_, v_simpBody_2647_, v_a_2648_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
lean_object* v_result_2660_; uint8_t v_tag_2661_; 
v_result_2660_ = lean_ctor_get(v___y_2658_, 0);
lean_inc_ref(v_result_2660_);
lean_dec(v___y_2658_);
v_tag_2661_ = 0;
struct lean_results_1 _res = {v_result_2660_, v_tag_2661_};
return _res;
}
else
{
uint8_t v_tag_2662_; 
v_tag_2662_ = 1;
struct lean_results_1 _res = {v___y_2658_, v_tag_2662_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpHave___boxed(lean_object* v_e_2663_, lean_object* v_simpBody_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_){
_start:
{
lean_object* v_res_2675_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpHave(v_e_2663_, v_simpBody_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_);
v_res_2675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2675_, 0, _res.v0);
}
lean_dec(v_a_2673_);
lean_dec_ref(v_a_2672_);
lean_dec(v_a_2671_);
lean_dec_ref(v_a_2670_);
lean_dec(v_a_2669_);
lean_dec_ref(v_a_2668_);
lean_dec(v_a_2667_);
lean_dec_ref(v_a_2666_);
lean_dec(v_a_2665_);
return v_res_2675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused(lean_object* v_e_u2081_2676_, lean_object* v_simpBody_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_){
_start:
{
lean_object* v___y_2688_; uint8_t v___y_2689_; 
lean_inc_ref(v_e_u2081_2676_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore(v_e_u2081_2676_, v_simpBody_2677_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_, v_a_2682_, v_a_2683_, v_a_2684_, v_a_2685_, v_a_2686_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
if (v___y_2689_ == 0)
{
lean_object* v_result_2690_; 
v_result_2690_ = lean_ctor_get(v___y_2688_, 0);
lean_inc_ref(v_result_2690_);
if (lean_ptr_tag(v_result_2690_) == 0)
{
lean_object* v_00_u03b1_2691_; lean_object* v_u_2692_; uint8_t v_contextDependent_2693_; lean_object* v___y_2694_; uint8_t v___y_2695_; 
v_00_u03b1_2691_ = lean_ctor_get(v___y_2688_, 1);
lean_inc_ref(v_00_u03b1_2691_);
v_u_2692_ = lean_ctor_get(v___y_2688_, 2);
lean_inc(v_u_2692_);
lean_dec(v___y_2688_);
v_contextDependent_2693_ = lean_ctor_get_uint8(v_result_2690_, 1);
lean_dec_ref_known(v_result_2690_, 0);
lean_inc_ref(v_e_u2081_2676_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused(v_e_u2081_2676_, v_a_2683_, v_a_2684_, v_a_2685_, v_a_2686_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
if (v___y_2695_ == 0)
{
size_t v___x_2696_; size_t v___x_2697_; uint8_t v___x_2698_; 
v___x_2696_ = lean_ptr_addr(v_e_u2081_2676_);
lean_dec_ref(v_e_u2081_2676_);
v___x_2697_ = lean_ptr_addr(v___y_2694_);
v___x_2698_ = lean_usize_dec_eq(v___x_2696_, v___x_2697_);
if (v___x_2698_ == 0)
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; uint8_t v_tag_2705_; 
v___x_2699_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3));
v___x_2700_ = lean_box(0);
v___x_2701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2701_, 0, v_u_2692_);
lean_ctor_set(v___x_2701_, 1, v___x_2700_);
v___x_2702_ = l_Lean_mkConst(v___x_2699_, v___x_2701_);
lean_inc(v___y_2694_);
v___x_2703_ = l_Lean_mkAppB(v___x_2702_, v_00_u03b1_2691_, v___y_2694_);
v___x_2704_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2704_, 0, v___y_2694_);
lean_ctor_set(v___x_2704_, 1, v___x_2703_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*2, v___x_2698_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*2 + 1, v_contextDependent_2693_);
v_tag_2705_ = 0;
struct lean_results_1 _res = {v___x_2704_, v_tag_2705_};
return _res;
}
else
{
lean_object* v___x_2706_; uint8_t v_tag_2707_; 
lean_dec(v___y_2694_);
lean_dec(v_u_2692_);
lean_dec_ref(v_00_u03b1_2691_);
v___x_2706_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_2693_);
v_tag_2707_ = 0;
struct lean_results_1 _res = {v___x_2706_, v_tag_2707_};
return _res;
}
}
else
{
uint8_t v_tag_2708_; 
lean_dec(v_u_2692_);
lean_dec_ref(v_00_u03b1_2691_);
lean_dec_ref(v_e_u2081_2676_);
v_tag_2708_ = 1;
struct lean_results_1 _res = {v___y_2694_, v_tag_2708_};
return _res;
}
}
else
{
lean_object* v_00_u03b1_2709_; lean_object* v_u_2710_; lean_object* v_e_x27_2711_; lean_object* v_proof_2712_; uint8_t v_contextDependent_2713_; lean_object* v___y_2714_; uint8_t v___y_2715_; 
v_00_u03b1_2709_ = lean_ctor_get(v___y_2688_, 1);
lean_inc_ref(v_00_u03b1_2709_);
v_u_2710_ = lean_ctor_get(v___y_2688_, 2);
lean_inc(v_u_2710_);
lean_dec(v___y_2688_);
v_e_x27_2711_ = lean_ctor_get(v_result_2690_, 0);
v_proof_2712_ = lean_ctor_get(v_result_2690_, 1);
v_contextDependent_2713_ = lean_ctor_get_uint8(v_result_2690_, sizeof(void*)*2 + 1);
lean_inc_ref(v_e_x27_2711_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaUnused(v_e_x27_2711_, v_a_2683_, v_a_2684_, v_a_2685_, v_a_2686_);
v___y_2714_ = _res.v0;
v___y_2715_ = _res.v1;
}
if (v___y_2715_ == 0)
{
size_t v___x_2716_; size_t v___x_2717_; uint8_t v___x_2718_; 
v___x_2716_ = lean_ptr_addr(v_e_x27_2711_);
v___x_2717_ = lean_ptr_addr(v___y_2714_);
v___x_2718_ = lean_usize_dec_eq(v___x_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2734_; 
lean_inc_ref(v_proof_2712_);
lean_inc_ref(v_e_x27_2711_);
v_isSharedCheck_2734_ = !lean_is_exclusive(v_result_2690_);
if (v_isSharedCheck_2734_ == 0)
{
lean_object* v_unused_2735_; lean_object* v_unused_2736_; 
v_unused_2735_ = lean_ctor_get(v_result_2690_, 1);
lean_dec(v_unused_2735_);
v_unused_2736_ = lean_ctor_get(v_result_2690_, 0);
lean_dec(v_unused_2736_);
v___x_2720_ = v_result_2690_;
v_isShared_2721_ = v_isSharedCheck_2734_;
goto v_resetjp_2719_;
}
else
{
lean_dec(v_result_2690_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2734_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2731_; 
v___x_2722_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_simpHaveCore___closed__1));
v___x_2723_ = lean_box(0);
v___x_2724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2724_, 0, v_u_2710_);
lean_ctor_set(v___x_2724_, 1, v___x_2723_);
lean_inc_ref(v___x_2724_);
v___x_2725_ = l_Lean_mkConst(v___x_2722_, v___x_2724_);
v___x_2726_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Have_0__Lean_Meta_Sym_Simp_toBetaApp_go___closed__3));
v___x_2727_ = l_Lean_mkConst(v___x_2726_, v___x_2724_);
lean_inc_n(v___y_2714_, 2);
lean_inc_ref(v_00_u03b1_2709_);
v___x_2728_ = l_Lean_mkAppB(v___x_2727_, v_00_u03b1_2709_, v___y_2714_);
v___x_2729_ = l_Lean_mkApp6(v___x_2725_, v_00_u03b1_2709_, v_e_u2081_2676_, v_e_x27_2711_, v___y_2714_, v_proof_2712_, v___x_2728_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 1, v___x_2729_);
lean_ctor_set(v___x_2720_, 0, v___y_2714_);
v___x_2731_ = v___x_2720_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v___y_2714_);
lean_ctor_set(v_reuseFailAlloc_2733_, 1, v___x_2729_);
lean_ctor_set_uint8(v_reuseFailAlloc_2733_, sizeof(void*)*2 + 1, v_contextDependent_2713_);
v___x_2731_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
uint8_t v_tag_2732_; 
lean_ctor_set_uint8(v___x_2731_, sizeof(void*)*2, v___x_2718_);
v_tag_2732_ = 0;
struct lean_results_1 _res = {v___x_2731_, v_tag_2732_};
return _res;
}
}
}
else
{
uint8_t v_tag_2737_; 
lean_dec(v___y_2714_);
lean_dec(v_u_2710_);
lean_dec_ref(v_00_u03b1_2709_);
lean_dec_ref(v_e_u2081_2676_);
v_tag_2737_ = 0;
struct lean_results_1 _res = {v_result_2690_, v_tag_2737_};
return _res;
}
}
else
{
uint8_t v_tag_2738_; 
lean_dec(v_u_2710_);
lean_dec_ref_known(v_result_2690_, 2);
lean_dec_ref(v_00_u03b1_2709_);
lean_dec_ref(v_e_u2081_2676_);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2714_, v_tag_2738_};
return _res;
}
}
}
else
{
uint8_t v_tag_2739_; 
lean_dec_ref(v_e_u2081_2676_);
v_tag_2739_ = 1;
struct lean_results_1 _res = {v___y_2688_, v_tag_2739_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused___boxed(lean_object* v_e_u2081_2740_, lean_object* v_simpBody_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v_res_2752_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused(v_e_u2081_2740_, v_simpBody_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_, v_a_2750_);
v_res_2752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2752_, 0, _res.v0);
}
lean_dec(v_a_2750_);
lean_dec_ref(v_a_2749_);
lean_dec(v_a_2748_);
lean_dec_ref(v_a_2747_);
lean_dec(v_a_2746_);
lean_dec_ref(v_a_2745_);
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
return v_res_2752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLet_x27(lean_object* v_simpBody_2753_, lean_object* v_e_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_){
_start:
{
uint8_t v___x_2765_; 
v___x_2765_ = l_Lean_Expr_letNondep_x21(v_e_2754_);
if (v___x_2765_ == 0)
{
lean_object* v___x_2766_; uint8_t v_tag_2767_; 
lean_dec_ref(v_e_2754_);
lean_dec_ref(v_simpBody_2753_);
v___x_2766_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2766_, 0, v___x_2765_);
lean_ctor_set_uint8(v___x_2766_, 1, v___x_2765_);
v_tag_2767_ = 0;
struct lean_results_1 _res = {v___x_2766_, v_tag_2767_};
return _res;
}
else
{
return l_Lean_Meta_Sym_Simp_simpHaveAndZetaUnused(v_e_2754_, v_simpBody_2753_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_, v_a_2759_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLet_x27___boxed(lean_object* v_simpBody_2770_, lean_object* v_e_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_){
_start:
{
lean_object* v_res_2782_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLet_x27(v_simpBody_2770_, v_e_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
v_res_2782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2782_, 0, _res.v0);
}
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
lean_dec(v_a_2776_);
lean_dec_ref(v_a_2775_);
lean_dec(v_a_2774_);
lean_dec_ref(v_a_2773_);
lean_dec(v_a_2772_);
return v_res_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_simpLet(lean_object* v_e_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_simpLet___closed__0));
return l_Lean_Meta_Sym_Simp_simpLet_x27(v___x_2795_, v_e_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_simpLet___boxed(lean_object* v_e_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_){
_start:
{
lean_object* v_res_2809_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpLet(v_e_2798_, v_a_2799_, v_a_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_);
v_res_2809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2809_, 0, _res.v0);
}
lean_dec(v_a_2807_);
lean_dec_ref(v_a_2806_);
lean_dec(v_a_2805_);
lean_dec_ref(v_a_2804_);
lean_dec(v_a_2803_);
lean_dec_ref(v_a_2802_);
lean_dec(v_a_2801_);
lean_dec_ref(v_a_2800_);
lean_dec(v_a_2799_);
return v_res_2809_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Lambda(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_HaveTelescope(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Have(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_Lambda(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HaveTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default = _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default();
lean_mark_persistent(l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult_default);
l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult = _init_l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult();
lean_mark_persistent(l_Lean_Meta_Sym_Simp_instInhabitedToBetaAppResult);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Have(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_Lambda(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_HaveTelescope(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Have(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_Lambda(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_HaveTelescope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Have(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Have(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Have(builtin);
}
#ifdef __cplusplus
}
#endif
