// Lean compiler output
// Module: Lean.Meta.GeneralizeVars
// Imports: public import Lean.Meta.Basic public import Lean.Util.CollectFVars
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
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_sortFVarIds___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGeneralizationForbiddenSet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGeneralizationForbiddenSet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFVarSetToGeneralize(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFVarSetToGeneralize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFVarsToGeneralize(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFVarsToGeneralize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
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
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(lean_object* v_k_45_, lean_object* v_t_46_){
_start:
{
if (!lean_is_scalar(v_t_46_))
{
lean_object* v_k_47_; lean_object* v_l_48_; lean_object* v_r_49_; uint8_t v___x_50_; 
v_k_47_ = lean_ctor_get(v_t_46_, 1);
v_l_48_ = lean_ctor_get(v_t_46_, 3);
v_r_49_ = lean_ctor_get(v_t_46_, 4);
v___x_50_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_45_, v_k_47_);
switch(v___x_50_)
{
case 0:
{
v_t_46_ = v_l_48_;
goto _start;
}
case 1:
{
uint8_t v___x_52_; 
v___x_52_ = 1;
return v___x_52_;
}
case 2:
{
v_t_46_ = v_r_49_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_54_; 
v___x_54_ = 0;
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg___boxed(lean_object* v_k_55_, lean_object* v_t_56_){
_start:
{
uint8_t v_res_57_; lean_object* v_r_58_; 
v_res_57_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v_k_55_, v_t_56_);
lean_dec(v_t_56_);
lean_dec(v_k_55_);
v_r_58_ = lean_box(v_res_57_);
return v_r_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(lean_object* v_init_59_, lean_object* v_x_60_){
_start:
{
if (!lean_is_scalar(v_x_60_))
{
lean_object* v_k_62_; lean_object* v_l_63_; lean_object* v_r_64_; lean_object* v___y_65_; uint8_t v___y_66_; lean_object* v_a_67_; lean_object* v_fst_68_; lean_object* v_snd_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_86_; 
v_k_62_ = lean_ctor_get(v_x_60_, 1);
lean_inc(v_k_62_);
v_l_63_ = lean_ctor_get(v_x_60_, 3);
lean_inc(v_l_63_);
v_r_64_ = lean_ctor_get(v_x_60_, 4);
lean_inc(v_r_64_);
lean_dec_ref_known(v_x_60_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(v_init_59_, v_l_63_);
v___y_65_ = _res.v0;
v___y_66_ = _res.v1;
}
v_a_67_ = lean_ctor_get(v___y_65_, 0);
lean_inc(v_a_67_);
lean_dec(v___y_65_);
v_fst_68_ = lean_ctor_get(v_a_67_, 0);
v_snd_69_ = lean_ctor_get(v_a_67_, 1);
v_isSharedCheck_86_ = !lean_is_exclusive(v_a_67_);
if (v_isSharedCheck_86_ == 0)
{
v___x_71_ = v_a_67_;
v_isShared_72_ = v_isSharedCheck_86_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_snd_69_);
lean_inc(v_fst_68_);
lean_dec(v_a_67_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_86_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
uint8_t v___x_73_; 
v___x_73_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v_k_62_, v_snd_69_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_77_; 
lean_inc(v_k_62_);
v___x_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_74_, 0, v_k_62_);
lean_ctor_set(v___x_74_, 1, v_fst_68_);
v___x_75_ = l_Lean_FVarIdSet_insert(v_snd_69_, v_k_62_);
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 1, v___x_75_);
lean_ctor_set(v___x_71_, 0, v___x_74_);
v___x_77_ = v___x_71_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v___x_75_);
v___x_77_ = v_reuseFailAlloc_80_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
v_init_59_ = v___x_77_;
v_x_60_ = v_r_64_;
goto _start;
}
}
else
{
lean_object* v___x_82_; 
lean_dec(v_k_62_);
if (v_isShared_72_ == 0)
{
v___x_82_ = v___x_71_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v_fst_68_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_snd_69_);
v___x_82_ = v_reuseFailAlloc_85_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
v_init_59_ = v___x_82_;
v_x_60_ = v_r_64_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_87_; uint8_t v_tag_88_; 
v___x_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_87_, 0, v_init_59_);
v_tag_88_ = 0;
struct lean_results_1 _res = {v___x_87_, v_tag_88_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg___boxed(lean_object* v_init_89_, lean_object* v_x_90_, lean_object* v___y_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(v_init_89_, v_x_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
return v_res_92_;
}
}
static lean_object* _init_l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = ((lean_object*)(l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__0));
v___x_96_ = lean_box(1);
v___x_97_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_96_, v___x_95_);
return v___x_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit(lean_object* v_fvarId_98_, lean_object* v_todo_99_, lean_object* v_s_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_a_107_; lean_object* v_s_x27_119_; lean_object* v___y_120_; lean_object* v___y_121_; lean_object* v___y_122_; lean_object* v___y_123_; lean_object* v___y_129_; uint8_t v___y_130_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_98_, v_a_101_, v_a_103_, v_a_104_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
if (v___y_130_ == 0)
{
lean_object* v___x_131_; lean_object* v___y_132_; uint8_t v___y_133_; lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v___x_136_; lean_object* v___x_137_; 
v___x_131_ = l_Lean_LocalDecl_type(v___y_129_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(v___x_131_, v_a_102_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
v___x_134_ = lean_obj_once(&l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1, &l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1_once, _init_l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__1);
v___x_135_ = l_Lean_collectFVars(v___x_134_, v___y_132_);
v___x_136_ = 0;
v___x_137_ = l_Lean_LocalDecl_value_x3f(v___y_129_, v___x_136_);
lean_dec(v___y_129_);
if (lean_obj_tag(v___x_137_) == 1)
{
lean_object* v_val_138_; lean_object* v___y_139_; uint8_t v___y_140_; lean_object* v___x_141_; 
v_val_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_val_138_);
lean_dec_ref_known(v___x_137_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(v_val_138_, v_a_102_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
v___x_141_ = l_Lean_collectFVars(v___x_135_, v___y_139_);
v_s_x27_119_ = v___x_141_;
v___y_120_ = v_a_101_;
v___y_121_ = v_a_102_;
v___y_122_ = v_a_103_;
v___y_123_ = v_a_104_;
goto v___jp_118_;
}
else
{
lean_dec(v___x_137_);
v_s_x27_119_ = v___x_135_;
v___y_120_ = v_a_101_;
v___y_121_ = v_a_102_;
v___y_122_ = v_a_103_;
v___y_123_ = v_a_104_;
goto v___jp_118_;
}
}
else
{
uint8_t v_tag_142_; 
lean_dec(v_s_100_);
lean_dec(v_todo_99_);
v_tag_142_ = 1;
struct lean_results_1 _res = {v___y_129_, v_tag_142_};
return _res;
}
v___jp_106_:
{
lean_object* v_fst_108_; lean_object* v_snd_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_117_; 
v_fst_108_ = lean_ctor_get(v_a_107_, 0);
v_snd_109_ = lean_ctor_get(v_a_107_, 1);
v_isSharedCheck_117_ = !lean_is_exclusive(v_a_107_);
if (v_isSharedCheck_117_ == 0)
{
v___x_111_ = v_a_107_;
v_isShared_112_ = v_isSharedCheck_117_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_snd_109_);
lean_inc(v_fst_108_);
lean_dec(v_a_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_117_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_114_; 
if (v_isShared_112_ == 0)
{
v___x_114_ = v___x_111_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_fst_108_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_snd_109_);
v___x_114_ = v_reuseFailAlloc_116_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
uint8_t v_tag_115_; 
v_tag_115_ = 0;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
}
}
v___jp_118_:
{
lean_object* v_fvarSet_124_; lean_object* v___x_125_; lean_object* v___y_126_; uint8_t v___y_127_; lean_object* v_a_128_; 
v_fvarSet_124_ = lean_ctor_get(v_s_x27_119_, 1);
lean_inc(v_fvarSet_124_);
lean_dec_ref(v_s_x27_119_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v_todo_99_);
lean_ctor_set(v___x_125_, 1, v_s_100_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(v___x_125_, v_fvarSet_124_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
v_a_128_ = lean_ctor_get(v___y_126_, 0);
lean_inc(v_a_128_);
lean_dec(v___y_126_);
v_a_107_ = v_a_128_;
goto v___jp_106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___boxed(lean_object* v_fvarId_143_, lean_object* v_todo_144_, lean_object* v_s_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit(v_fvarId_143_, v_todo_144_, v_s_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
return v_res_151_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0(lean_object* v_00_u03b2_152_, lean_object* v_k_153_, lean_object* v_t_154_){
_start:
{
uint8_t v___x_155_; 
v___x_155_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v_k_153_, v_t_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___boxed(lean_object* v_00_u03b2_156_, lean_object* v_k_157_, lean_object* v_t_158_){
_start:
{
uint8_t v_res_159_; lean_object* v_r_160_; 
v_res_159_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0(v_00_u03b2_156_, v_k_157_, v_t_158_);
lean_dec(v_t_158_);
lean_dec(v_k_157_);
v_r_160_ = lean_box(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1(lean_object* v_init_161_, lean_object* v_x_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___redArg(v_init_161_, v_x_162_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1___boxed(lean_object* v_init_170_, lean_object* v_x_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__1(v_init_170_, v_x_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop(lean_object* v_todo_178_, lean_object* v_s_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
if (!lean_is_scalar(v_todo_178_))
{
lean_object* v_head_186_; lean_object* v_tail_187_; uint8_t v___x_188_; 
v_head_186_ = lean_ctor_get(v_todo_178_, 0);
lean_inc(v_head_186_);
v_tail_187_ = lean_ctor_get(v_todo_178_, 1);
lean_inc(v_tail_187_);
lean_dec_ref_known(v_todo_178_, 2);
v___x_188_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v_head_186_, v_s_179_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___y_190_; uint8_t v___y_191_; 
lean_inc(v_head_186_);
v___x_189_ = l_Lean_FVarIdSet_insert(v_s_179_, v_head_186_);
{
struct lean_results_1 _res = l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit(v_head_186_, v_tail_187_, v___x_189_, v_a_180_, v_a_181_, v_a_182_, v_a_183_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
if (v___y_191_ == 0)
{
lean_object* v_fst_192_; lean_object* v_snd_193_; 
v_fst_192_ = lean_ctor_get(v___y_190_, 0);
lean_inc(v_fst_192_);
v_snd_193_ = lean_ctor_get(v___y_190_, 1);
lean_inc(v_snd_193_);
lean_dec(v___y_190_);
v_todo_178_ = v_fst_192_;
v_s_179_ = v_snd_193_;
goto _start;
}
else
{
uint8_t v_tag_196_; 
v_tag_196_ = 1;
struct lean_results_1 _res = {v___y_190_, v_tag_196_};
return _res;
}
}
else
{
lean_dec(v_head_186_);
v_todo_178_ = v_tail_187_;
goto _start;
}
}
else
{
uint8_t v_tag_185_; 
v_tag_185_ = 0;
struct lean_results_1 _res = {v_s_179_, v_tag_185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop___boxed(lean_object* v_todo_199_, lean_object* v_s_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop(v_todo_199_, v_s_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0(lean_object* v_as_207_, size_t v_sz_208_, size_t v_i_209_, lean_object* v_b_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_a_217_; uint8_t v___x_222_; 
v___x_222_ = lean_usize_dec_lt(v_i_209_, v_sz_208_);
if (v___x_222_ == 0)
{
uint8_t v_tag_223_; 
v_tag_223_ = 0;
struct lean_results_1 _res = {v_b_210_, v_tag_223_};
return _res;
}
else
{
lean_object* v_fst_224_; lean_object* v_snd_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_247_; 
v_fst_224_ = lean_ctor_get(v_b_210_, 0);
v_snd_225_ = lean_ctor_get(v_b_210_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_b_210_);
if (v_isSharedCheck_247_ == 0)
{
v___x_227_ = v_b_210_;
v_isShared_228_ = v_isSharedCheck_247_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_snd_225_);
lean_inc(v_fst_224_);
lean_dec(v_b_210_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_247_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v_a_229_; uint8_t v___x_230_; 
v_a_229_ = lean_array_uget_borrowed(v_as_207_, v_i_209_);
v___x_230_ = l_Lean_Expr_isFVar(v_a_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; 
lean_inc(v_a_229_);
v___x_231_ = lean_infer_type(v_a_229_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
if (lean_ptr_tag(v___x_231_) == 0)
{
lean_object* v_a_232_; lean_object* v___y_233_; uint8_t v___y_234_; 
v_a_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_a_232_);
lean_dec_ref_known(v___x_231_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__2___redArg(v_a_232_, v___y_212_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
if (v___y_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_235_ = l_Lean_collectFVars(v_fst_224_, v___y_233_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_235_);
v___x_237_ = v___x_227_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_snd_225_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
v_a_217_ = v___x_237_;
goto v___jp_216_;
}
}
else
{
uint8_t v_tag_239_; 
lean_del_object(v___x_227_);
lean_dec(v_snd_225_);
lean_dec(v_fst_224_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_233_, v_tag_239_};
return _res;
}
}
else
{
lean_object* v_a_240_; uint8_t v_tag_241_; 
lean_del_object(v___x_227_);
lean_dec(v_snd_225_);
lean_dec(v_fst_224_);
v_a_240_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_a_240_);
lean_dec_ref_known(v___x_231_, 1);
v_tag_241_ = 1;
struct lean_results_1 _res = {v_a_240_, v_tag_241_};
return _res;
}
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_242_ = l_Lean_Expr_fvarId_x21(v_a_229_);
v___x_243_ = lean_array_push(v_snd_225_, v___x_242_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 1, v___x_243_);
v___x_245_ = v___x_227_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_fst_224_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
v_a_217_ = v___x_245_;
goto v___jp_216_;
}
}
}
}
v___jp_216_:
{
size_t v___x_218_; size_t v___x_219_; 
v___x_218_ = ((size_t)1ULL);
v___x_219_ = lean_usize_add(v_i_209_, v___x_218_);
v_i_209_ = v___x_219_;
v_b_210_ = v_a_217_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0___boxed(lean_object* v_as_248_, lean_object* v_sz_249_, lean_object* v_i_250_, lean_object* v_b_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
size_t v_sz_boxed_257_; size_t v_i_boxed_258_; lean_object* v_res_259_; 
v_sz_boxed_257_ = lean_unbox_usize(v_sz_249_);
lean_dec(v_sz_249_);
v_i_boxed_258_ = lean_unbox_usize(v_i_250_);
lean_dec(v_i_250_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0(v_as_248_, v_sz_boxed_257_, v_i_boxed_258_, v_b_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
lean_dec_ref(v_as_248_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGeneralizationForbiddenSet(lean_object* v_targets_260_, lean_object* v_forbidden_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v_todo_267_; lean_object* v_s_268_; lean_object* v___x_269_; size_t v_sz_270_; size_t v___x_271_; lean_object* v___y_272_; uint8_t v___y_273_; 
v_todo_267_ = ((lean_object*)(l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit___closed__0));
v_s_268_ = l_Lean_CollectFVars_State_ofFVarSet(v_forbidden_261_, v_todo_267_);
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v_s_268_);
lean_ctor_set(v___x_269_, 1, v_todo_267_);
v_sz_270_ = lean_array_size(v_targets_260_);
v___x_271_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGeneralizationForbiddenSet_spec__0(v_targets_260_, v_sz_270_, v___x_271_, v___x_269_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
lean_object* v_fst_274_; lean_object* v_snd_275_; lean_object* v_fvarSet_276_; lean_object* v___x_277_; 
v_fst_274_ = lean_ctor_get(v___y_272_, 0);
lean_inc(v_fst_274_);
v_snd_275_ = lean_ctor_get(v___y_272_, 1);
lean_inc(v_snd_275_);
lean_dec(v___y_272_);
v_fvarSet_276_ = lean_ctor_get(v_fst_274_, 1);
lean_inc(v_fvarSet_276_);
lean_dec(v_fst_274_);
v___x_277_ = lean_array_to_list(v_snd_275_);
return l___private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_loop(v___x_277_, v_fvarSet_276_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
}
else
{
uint8_t v_tag_280_; 
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_272_, v_tag_280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGeneralizationForbiddenSet___boxed(lean_object* v_targets_281_, lean_object* v_forbidden_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkGeneralizationForbiddenSet(v_targets_281_, v_forbidden_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v_a_286_);
lean_dec_ref(v_a_285_);
lean_dec(v_a_284_);
lean_dec_ref(v_a_283_);
lean_dec_ref(v_targets_281_);
return v_res_288_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1(uint8_t v___y_289_, lean_object* v_x_290_){
_start:
{
return v___y_289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed(lean_object* v___y_291_, lean_object* v_x_292_){
_start:
{
uint8_t v___y_7519__boxed_293_; uint8_t v_res_294_; lean_object* v_r_295_; 
v___y_7519__boxed_293_ = lean_unbox(v___y_291_);
v_res_294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1(v___y_7519__boxed_293_, v_x_292_);
lean_dec(v_x_292_);
v_r_295_ = lean_box(v_res_294_);
return v_r_295_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0(lean_object* v_fst_296_, lean_object* v_x_297_){
_start:
{
uint8_t v___x_298_; 
v___x_298_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v_x_297_, v_fst_296_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed(lean_object* v_fst_299_, lean_object* v_x_300_){
_start:
{
uint8_t v_res_301_; lean_object* v_r_302_; 
v_res_301_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0(v_fst_299_, v_x_300_);
lean_dec(v_x_300_);
lean_dec(v_fst_299_);
v_r_302_ = lean_box(v_res_301_);
return v_r_302_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_303_ = lean_box(0);
v___x_304_ = lean_unsigned_to_nat(16u);
v___x_305_ = lean_mk_array(v___x_304_, v___x_303_);
return v___x_305_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_306_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__0);
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_307_);
lean_ctor_set(v___x_308_, 1, v___x_306_);
return v___x_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg(lean_object* v_forbidden_309_, uint8_t v_ignoreLetDecls_310_, lean_object* v_as_311_, size_t v_sz_312_, size_t v_i_313_, lean_object* v_b_314_, lean_object* v___y_315_){
_start:
{
uint8_t v___x_317_; 
v___x_317_ = lean_usize_dec_lt(v_i_313_, v_sz_312_);
if (v___x_317_ == 0)
{
uint8_t v_tag_318_; 
v_tag_318_ = 0;
struct lean_results_1 _res = {v_b_314_, v_tag_318_};
return _res;
}
else
{
lean_object* v_snd_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_478_; 
v_snd_319_ = lean_ctor_get(v_b_314_, 1);
v_isSharedCheck_478_ = !lean_is_exclusive(v_b_314_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_b_314_, 0);
lean_dec(v_unused_479_);
v___x_321_ = v_b_314_;
v_isShared_322_ = v_isSharedCheck_478_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_snd_319_);
lean_dec(v_b_314_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_478_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v_a_325_; lean_object* v_a_333_; 
v___x_323_ = lean_box(0);
v_a_333_ = lean_array_uget_borrowed(v_as_311_, v_i_313_);
if (!lean_is_scalar(v_a_333_))
{
lean_object* v_val_334_; lean_object* v_fst_335_; lean_object* v_snd_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_477_; 
v_val_334_ = lean_ctor_get(v_a_333_, 0);
v_fst_335_ = lean_ctor_get(v_snd_319_, 0);
v_snd_336_ = lean_ctor_get(v_snd_319_, 1);
v_isSharedCheck_477_ = !lean_is_exclusive(v_snd_319_);
if (v_isSharedCheck_477_ == 0)
{
v___x_338_ = v_snd_319_;
v_isShared_339_ = v_isSharedCheck_477_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_snd_336_);
lean_inc(v_fst_335_);
lean_dec(v_snd_319_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_477_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_344_; uint8_t v_a_346_; uint8_t v_fst_352_; lean_object* v_mctx_353_; lean_object* v___y_369_; uint8_t v_fst_375_; lean_object* v_snd_376_; lean_object* v___y_393_; uint8_t v_fst_398_; lean_object* v_mctx_399_; lean_object* v___y_415_; uint8_t v___x_420_; 
v___x_344_ = l_Lean_LocalDecl_fvarId(v_val_334_);
v___x_420_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v___x_344_, v_forbidden_309_);
if (v___x_420_ == 0)
{
uint8_t v___x_421_; 
v___x_421_ = l_Lean_LocalDecl_isAuxDecl(v_val_334_);
if (v___x_421_ == 0)
{
uint8_t v___x_422_; uint8_t v___x_423_; 
v___x_422_ = l_Lean_LocalDecl_binderInfo(v_val_334_);
v___x_423_ = l_Lean_BinderInfo_isInstImplicit(v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___f_424_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v_snd_428_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; uint8_t v___y_443_; 
lean_inc(v_fst_335_);
v___f_424_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_424_, 0, v_fst_335_);
if (v_ignoreLetDecls_310_ == 0)
{
lean_del_object(v___x_338_);
v___y_443_ = v___x_420_;
goto v___jp_442_;
}
else
{
uint8_t v___x_475_; 
v___x_475_ = l_Lean_LocalDecl_isLet(v_val_334_, v___x_420_);
if (v___x_475_ == 0)
{
lean_del_object(v___x_338_);
v___y_443_ = v___x_475_;
goto v___jp_442_;
}
else
{
lean_dec_ref(v___f_424_);
lean_dec(v___x_344_);
goto v___jp_340_;
}
}
v___jp_425_:
{
uint8_t v___x_429_; 
v___x_429_ = l_Lean_Expr_hasFVar(v___y_427_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; 
v___x_430_ = l_Lean_Expr_hasMVar(v___y_427_);
if (v___x_430_ == 0)
{
lean_dec_ref(v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec_ref(v___f_424_);
v_fst_375_ = v___x_430_;
v_snd_376_ = v_snd_428_;
goto v___jp_374_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___y_426_, v___y_427_, v_snd_428_);
v___y_393_ = v___x_431_;
goto v___jp_392_;
}
}
else
{
lean_object* v___x_432_; 
v___x_432_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___y_426_, v___y_427_, v_snd_428_);
v___y_393_ = v___x_432_;
goto v___jp_392_;
}
}
v___jp_433_:
{
lean_object* v_fst_437_; uint8_t v___x_438_; 
v_fst_437_ = lean_ctor_get(v___y_436_, 0);
v___x_438_ = lean_unbox(v_fst_437_);
if (v___x_438_ == 0)
{
lean_object* v_snd_439_; 
v_snd_439_ = lean_ctor_get(v___y_436_, 1);
lean_inc(v_snd_439_);
lean_dec_ref(v___y_436_);
v___y_426_ = v___y_434_;
v___y_427_ = v___y_435_;
v_snd_428_ = v_snd_439_;
goto v___jp_425_;
}
else
{
lean_object* v_snd_440_; uint8_t v___x_441_; 
lean_inc(v_fst_437_);
lean_dec_ref(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec_ref(v___f_424_);
v_snd_440_ = lean_ctor_get(v___y_436_, 1);
lean_inc(v_snd_440_);
lean_dec_ref(v___y_436_);
v___x_441_ = lean_unbox(v_fst_437_);
lean_dec(v_fst_437_);
v_fst_375_ = v___x_441_;
v_snd_376_ = v_snd_440_;
goto v___jp_374_;
}
}
v___jp_442_:
{
lean_object* v___x_444_; lean_object* v___f_445_; 
v___x_444_ = lean_box(v___y_443_);
v___f_445_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed), 2, 1);
lean_closure_set(v___f_445_, 0, v___x_444_);
if (lean_obj_tag(v_val_334_) == 0)
{
lean_object* v_type_446_; lean_object* v___x_447_; lean_object* v_mctx_448_; lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v_type_446_ = lean_ctor_get(v_val_334_, 3);
v___x_447_ = lean_st_ref_get(v___y_315_);
v_mctx_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc_ref_n(v_mctx_448_, 2);
lean_dec(v___x_447_);
v___x_449_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
lean_ctor_set(v___x_450_, 1, v_mctx_448_);
v___x_451_ = l_Lean_Expr_hasFVar(v_type_446_);
if (v___x_451_ == 0)
{
uint8_t v___x_452_; 
v___x_452_ = l_Lean_Expr_hasMVar(v_type_446_);
if (v___x_452_ == 0)
{
lean_dec_ref_known(v___x_450_, 2);
lean_dec_ref(v___f_445_);
lean_dec_ref(v___f_424_);
v_fst_398_ = v___x_452_;
v_mctx_399_ = v_mctx_448_;
goto v___jp_397_;
}
else
{
lean_object* v___x_453_; 
lean_dec_ref(v_mctx_448_);
lean_inc_ref(v_type_446_);
v___x_453_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_446_, v___x_450_);
v___y_415_ = v___x_453_;
goto v___jp_414_;
}
}
else
{
lean_object* v___x_454_; 
lean_dec_ref(v_mctx_448_);
lean_inc_ref(v_type_446_);
v___x_454_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_446_, v___x_450_);
v___y_415_ = v___x_454_;
goto v___jp_414_;
}
}
else
{
uint8_t v_nondep_455_; 
v_nondep_455_ = lean_ctor_get_uint8(v_val_334_, sizeof(void*)*5);
if (v_nondep_455_ == 0)
{
lean_object* v_type_456_; lean_object* v_value_457_; lean_object* v___x_458_; lean_object* v_mctx_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v_type_456_ = lean_ctor_get(v_val_334_, 3);
v_value_457_ = lean_ctor_get(v_val_334_, 4);
v___x_458_ = lean_st_ref_get(v___y_315_);
v_mctx_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc_ref(v_mctx_459_);
lean_dec(v___x_458_);
v___x_460_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
lean_ctor_set(v___x_461_, 1, v_mctx_459_);
v___x_462_ = l_Lean_Expr_hasFVar(v_type_456_);
if (v___x_462_ == 0)
{
uint8_t v___x_463_; 
v___x_463_ = l_Lean_Expr_hasMVar(v_type_456_);
if (v___x_463_ == 0)
{
lean_inc_ref(v_value_457_);
v___y_426_ = v___f_445_;
v___y_427_ = v_value_457_;
v_snd_428_ = v___x_461_;
goto v___jp_425_;
}
else
{
lean_object* v___x_464_; 
lean_inc_ref(v_type_456_);
lean_inc_ref(v___f_445_);
lean_inc_ref(v___f_424_);
v___x_464_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_456_, v___x_461_);
lean_inc_ref(v_value_457_);
v___y_434_ = v___f_445_;
v___y_435_ = v_value_457_;
v___y_436_ = v___x_464_;
goto v___jp_433_;
}
}
else
{
lean_object* v___x_465_; 
lean_inc_ref(v_type_456_);
lean_inc_ref(v___f_445_);
lean_inc_ref(v___f_424_);
v___x_465_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_456_, v___x_461_);
lean_inc_ref(v_value_457_);
v___y_434_ = v___f_445_;
v___y_435_ = v_value_457_;
v___y_436_ = v___x_465_;
goto v___jp_433_;
}
}
else
{
lean_object* v_type_466_; lean_object* v___x_467_; lean_object* v_mctx_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v_type_466_ = lean_ctor_get(v_val_334_, 3);
v___x_467_ = lean_st_ref_get(v___y_315_);
v_mctx_468_ = lean_ctor_get(v___x_467_, 0);
lean_inc_ref_n(v_mctx_468_, 2);
lean_dec(v___x_467_);
v___x_469_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v_mctx_468_);
v___x_471_ = l_Lean_Expr_hasFVar(v_type_466_);
if (v___x_471_ == 0)
{
uint8_t v___x_472_; 
v___x_472_ = l_Lean_Expr_hasMVar(v_type_466_);
if (v___x_472_ == 0)
{
lean_dec_ref_known(v___x_470_, 2);
lean_dec_ref(v___f_445_);
lean_dec_ref(v___f_424_);
v_fst_352_ = v___x_472_;
v_mctx_353_ = v_mctx_468_;
goto v___jp_351_;
}
else
{
lean_object* v___x_473_; 
lean_dec_ref(v_mctx_468_);
lean_inc_ref(v_type_466_);
v___x_473_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_466_, v___x_470_);
v___y_369_ = v___x_473_;
goto v___jp_368_;
}
}
else
{
lean_object* v___x_474_; 
lean_dec_ref(v_mctx_468_);
lean_inc_ref(v_type_466_);
v___x_474_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_424_, v___f_445_, v_type_466_, v___x_470_);
v___y_369_ = v___x_474_;
goto v___jp_368_;
}
}
}
}
}
else
{
lean_dec(v___x_344_);
goto v___jp_340_;
}
}
else
{
lean_dec(v___x_344_);
goto v___jp_340_;
}
}
else
{
lean_object* v___x_476_; 
lean_dec(v___x_344_);
lean_del_object(v___x_338_);
v___x_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_476_, 0, v_fst_335_);
lean_ctor_set(v___x_476_, 1, v_snd_336_);
v_a_325_ = v___x_476_;
goto v___jp_324_;
}
v___jp_340_:
{
lean_object* v___x_342_; 
if (v_isShared_339_ == 0)
{
v___x_342_ = v___x_338_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_fst_335_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_snd_336_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
v_a_325_ = v___x_342_;
goto v___jp_324_;
}
}
v___jp_345_:
{
if (v_a_346_ == 0)
{
lean_object* v___x_347_; 
lean_dec(v___x_344_);
v___x_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_347_, 0, v_fst_335_);
lean_ctor_set(v___x_347_, 1, v_snd_336_);
v_a_325_ = v___x_347_;
goto v___jp_324_;
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
lean_inc(v___x_344_);
v___x_348_ = l_Lean_FVarIdSet_insert(v_snd_336_, v___x_344_);
v___x_349_ = l_Lean_FVarIdSet_insert(v_fst_335_, v___x_344_);
v___x_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v___x_348_);
v_a_325_ = v___x_350_;
goto v___jp_324_;
}
}
v___jp_351_:
{
lean_object* v___x_354_; lean_object* v_cache_355_; lean_object* v_zetaDeltaFVarIds_356_; lean_object* v_postponed_357_; lean_object* v_diag_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_366_; 
v___x_354_ = lean_st_ref_take(v___y_315_);
v_cache_355_ = lean_ctor_get(v___x_354_, 1);
v_zetaDeltaFVarIds_356_ = lean_ctor_get(v___x_354_, 2);
v_postponed_357_ = lean_ctor_get(v___x_354_, 3);
v_diag_358_ = lean_ctor_get(v___x_354_, 4);
v_isSharedCheck_366_ = !lean_is_exclusive(v___x_354_);
if (v_isSharedCheck_366_ == 0)
{
lean_object* v_unused_367_; 
v_unused_367_ = lean_ctor_get(v___x_354_, 0);
lean_dec(v_unused_367_);
v___x_360_ = v___x_354_;
v_isShared_361_ = v_isSharedCheck_366_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_diag_358_);
lean_inc(v_postponed_357_);
lean_inc(v_zetaDeltaFVarIds_356_);
lean_inc(v_cache_355_);
lean_dec(v___x_354_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_366_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v___x_363_; 
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 0, v_mctx_353_);
v___x_363_ = v___x_360_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_mctx_353_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_cache_355_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v_zetaDeltaFVarIds_356_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_postponed_357_);
lean_ctor_set(v_reuseFailAlloc_365_, 4, v_diag_358_);
v___x_363_ = v_reuseFailAlloc_365_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_364_; 
v___x_364_ = lean_st_ref_put(v___y_315_, v___x_363_);
v_a_346_ = v_fst_352_;
goto v___jp_345_;
}
}
}
v___jp_368_:
{
lean_object* v_snd_370_; lean_object* v_fst_371_; lean_object* v_mctx_372_; uint8_t v___x_373_; 
v_snd_370_ = lean_ctor_get(v___y_369_, 1);
lean_inc(v_snd_370_);
v_fst_371_ = lean_ctor_get(v___y_369_, 0);
lean_inc(v_fst_371_);
lean_dec_ref(v___y_369_);
v_mctx_372_ = lean_ctor_get(v_snd_370_, 1);
lean_inc_ref(v_mctx_372_);
lean_dec(v_snd_370_);
v___x_373_ = lean_unbox(v_fst_371_);
lean_dec(v_fst_371_);
v_fst_352_ = v___x_373_;
v_mctx_353_ = v_mctx_372_;
goto v___jp_351_;
}
v___jp_374_:
{
lean_object* v_mctx_377_; lean_object* v___x_378_; lean_object* v_cache_379_; lean_object* v_zetaDeltaFVarIds_380_; lean_object* v_postponed_381_; lean_object* v_diag_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_390_; 
v_mctx_377_ = lean_ctor_get(v_snd_376_, 1);
lean_inc_ref(v_mctx_377_);
lean_dec_ref(v_snd_376_);
v___x_378_ = lean_st_ref_take(v___y_315_);
v_cache_379_ = lean_ctor_get(v___x_378_, 1);
v_zetaDeltaFVarIds_380_ = lean_ctor_get(v___x_378_, 2);
v_postponed_381_ = lean_ctor_get(v___x_378_, 3);
v_diag_382_ = lean_ctor_get(v___x_378_, 4);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_390_ == 0)
{
lean_object* v_unused_391_; 
v_unused_391_ = lean_ctor_get(v___x_378_, 0);
lean_dec(v_unused_391_);
v___x_384_ = v___x_378_;
v_isShared_385_ = v_isSharedCheck_390_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_diag_382_);
lean_inc(v_postponed_381_);
lean_inc(v_zetaDeltaFVarIds_380_);
lean_inc(v_cache_379_);
lean_dec(v___x_378_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_390_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 0, v_mctx_377_);
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_mctx_377_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_cache_379_);
lean_ctor_set(v_reuseFailAlloc_389_, 2, v_zetaDeltaFVarIds_380_);
lean_ctor_set(v_reuseFailAlloc_389_, 3, v_postponed_381_);
lean_ctor_set(v_reuseFailAlloc_389_, 4, v_diag_382_);
v___x_387_ = v_reuseFailAlloc_389_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; 
v___x_388_ = lean_st_ref_put(v___y_315_, v___x_387_);
v_a_346_ = v_fst_375_;
goto v___jp_345_;
}
}
}
v___jp_392_:
{
lean_object* v_fst_394_; lean_object* v_snd_395_; uint8_t v___x_396_; 
v_fst_394_ = lean_ctor_get(v___y_393_, 0);
lean_inc(v_fst_394_);
v_snd_395_ = lean_ctor_get(v___y_393_, 1);
lean_inc(v_snd_395_);
lean_dec_ref(v___y_393_);
v___x_396_ = lean_unbox(v_fst_394_);
lean_dec(v_fst_394_);
v_fst_375_ = v___x_396_;
v_snd_376_ = v_snd_395_;
goto v___jp_374_;
}
v___jp_397_:
{
lean_object* v___x_400_; lean_object* v_cache_401_; lean_object* v_zetaDeltaFVarIds_402_; lean_object* v_postponed_403_; lean_object* v_diag_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_412_; 
v___x_400_ = lean_st_ref_take(v___y_315_);
v_cache_401_ = lean_ctor_get(v___x_400_, 1);
v_zetaDeltaFVarIds_402_ = lean_ctor_get(v___x_400_, 2);
v_postponed_403_ = lean_ctor_get(v___x_400_, 3);
v_diag_404_ = lean_ctor_get(v___x_400_, 4);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; 
v_unused_413_ = lean_ctor_get(v___x_400_, 0);
lean_dec(v_unused_413_);
v___x_406_ = v___x_400_;
v_isShared_407_ = v_isSharedCheck_412_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_diag_404_);
lean_inc(v_postponed_403_);
lean_inc(v_zetaDeltaFVarIds_402_);
lean_inc(v_cache_401_);
lean_dec(v___x_400_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_412_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_409_; 
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v_mctx_399_);
v___x_409_ = v___x_406_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_mctx_399_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_cache_401_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v_zetaDeltaFVarIds_402_);
lean_ctor_set(v_reuseFailAlloc_411_, 3, v_postponed_403_);
lean_ctor_set(v_reuseFailAlloc_411_, 4, v_diag_404_);
v___x_409_ = v_reuseFailAlloc_411_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_st_ref_put(v___y_315_, v___x_409_);
v_a_346_ = v_fst_398_;
goto v___jp_345_;
}
}
}
v___jp_414_:
{
lean_object* v_snd_416_; lean_object* v_fst_417_; lean_object* v_mctx_418_; uint8_t v___x_419_; 
v_snd_416_ = lean_ctor_get(v___y_415_, 1);
lean_inc(v_snd_416_);
v_fst_417_ = lean_ctor_get(v___y_415_, 0);
lean_inc(v_fst_417_);
lean_dec_ref(v___y_415_);
v_mctx_418_ = lean_ctor_get(v_snd_416_, 1);
lean_inc_ref(v_mctx_418_);
lean_dec(v_snd_416_);
v___x_419_ = lean_unbox(v_fst_417_);
lean_dec(v_fst_417_);
v_fst_398_ = v___x_419_;
v_mctx_399_ = v_mctx_418_;
goto v___jp_397_;
}
}
}
else
{
v_a_325_ = v_snd_319_;
goto v___jp_324_;
}
v___jp_324_:
{
lean_object* v___x_327_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v_a_325_);
lean_ctor_set(v___x_321_, 0, v___x_323_);
v___x_327_ = v___x_321_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_a_325_);
v___x_327_ = v_reuseFailAlloc_332_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
size_t v___x_328_; size_t v___x_329_; 
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_add(v_i_313_, v___x_328_);
v_i_313_ = v___x_329_;
v_b_314_ = v___x_327_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_forbidden_480_, lean_object* v_ignoreLetDecls_481_, lean_object* v_as_482_, lean_object* v_sz_483_, lean_object* v_i_484_, lean_object* v_b_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_488_; size_t v_sz_boxed_489_; size_t v_i_boxed_490_; lean_object* v_res_491_; 
v_ignoreLetDecls_boxed_488_ = lean_unbox(v_ignoreLetDecls_481_);
v_sz_boxed_489_ = lean_unbox_usize(v_sz_483_);
lean_dec(v_sz_483_);
v_i_boxed_490_ = lean_unbox_usize(v_i_484_);
lean_dec(v_i_484_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg(v_forbidden_480_, v_ignoreLetDecls_boxed_488_, v_as_482_, v_sz_boxed_489_, v_i_boxed_490_, v_b_485_, v___y_486_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v_as_482_);
lean_dec(v_forbidden_480_);
return v_res_491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1(lean_object* v_forbidden_492_, uint8_t v_ignoreLetDecls_493_, lean_object* v_as_494_, size_t v_sz_495_, size_t v_i_496_, lean_object* v_b_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
uint8_t v___x_503_; 
v___x_503_ = lean_usize_dec_lt(v_i_496_, v_sz_495_);
if (v___x_503_ == 0)
{
uint8_t v_tag_504_; 
v_tag_504_ = 0;
struct lean_results_1 _res = {v_b_497_, v_tag_504_};
return _res;
}
else
{
lean_object* v_snd_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_664_; 
v_snd_505_ = lean_ctor_get(v_b_497_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v_b_497_);
if (v_isSharedCheck_664_ == 0)
{
lean_object* v_unused_665_; 
v_unused_665_ = lean_ctor_get(v_b_497_, 0);
lean_dec(v_unused_665_);
v___x_507_ = v_b_497_;
v_isShared_508_ = v_isSharedCheck_664_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_snd_505_);
lean_dec(v_b_497_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_664_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v_a_511_; lean_object* v_a_519_; 
v___x_509_ = lean_box(0);
v_a_519_ = lean_array_uget_borrowed(v_as_494_, v_i_496_);
if (!lean_is_scalar(v_a_519_))
{
lean_object* v_val_520_; lean_object* v_fst_521_; lean_object* v_snd_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_663_; 
v_val_520_ = lean_ctor_get(v_a_519_, 0);
v_fst_521_ = lean_ctor_get(v_snd_505_, 0);
v_snd_522_ = lean_ctor_get(v_snd_505_, 1);
v_isSharedCheck_663_ = !lean_is_exclusive(v_snd_505_);
if (v_isSharedCheck_663_ == 0)
{
v___x_524_ = v_snd_505_;
v_isShared_525_ = v_isSharedCheck_663_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_snd_522_);
lean_inc(v_fst_521_);
lean_dec(v_snd_505_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_663_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_530_; uint8_t v_a_532_; uint8_t v_fst_538_; lean_object* v_mctx_539_; lean_object* v___y_555_; uint8_t v_fst_561_; lean_object* v_snd_562_; lean_object* v___y_579_; uint8_t v_fst_584_; lean_object* v_mctx_585_; lean_object* v___y_601_; uint8_t v___x_606_; 
v___x_530_ = l_Lean_LocalDecl_fvarId(v_val_520_);
v___x_606_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v___x_530_, v_forbidden_492_);
if (v___x_606_ == 0)
{
uint8_t v___x_607_; 
v___x_607_ = l_Lean_LocalDecl_isAuxDecl(v_val_520_);
if (v___x_607_ == 0)
{
uint8_t v___x_608_; uint8_t v___x_609_; 
v___x_608_ = l_Lean_LocalDecl_binderInfo(v_val_520_);
v___x_609_ = l_Lean_BinderInfo_isInstImplicit(v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___f_610_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v_snd_614_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; uint8_t v___y_629_; 
lean_inc(v_fst_521_);
v___f_610_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_610_, 0, v_fst_521_);
if (v_ignoreLetDecls_493_ == 0)
{
lean_del_object(v___x_524_);
v___y_629_ = v___x_606_;
goto v___jp_628_;
}
else
{
uint8_t v___x_661_; 
v___x_661_ = l_Lean_LocalDecl_isLet(v_val_520_, v___x_606_);
if (v___x_661_ == 0)
{
lean_del_object(v___x_524_);
v___y_629_ = v___x_661_;
goto v___jp_628_;
}
else
{
lean_dec_ref(v___f_610_);
lean_dec(v___x_530_);
goto v___jp_526_;
}
}
v___jp_611_:
{
uint8_t v___x_615_; 
v___x_615_ = l_Lean_Expr_hasFVar(v___y_612_);
if (v___x_615_ == 0)
{
uint8_t v___x_616_; 
v___x_616_ = l_Lean_Expr_hasMVar(v___y_612_);
if (v___x_616_ == 0)
{
lean_dec_ref(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec_ref(v___f_610_);
v_fst_561_ = v___x_616_;
v_snd_562_ = v_snd_614_;
goto v___jp_560_;
}
else
{
lean_object* v___x_617_; 
v___x_617_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___y_613_, v___y_612_, v_snd_614_);
v___y_579_ = v___x_617_;
goto v___jp_578_;
}
}
else
{
lean_object* v___x_618_; 
v___x_618_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___y_613_, v___y_612_, v_snd_614_);
v___y_579_ = v___x_618_;
goto v___jp_578_;
}
}
v___jp_619_:
{
lean_object* v_fst_623_; uint8_t v___x_624_; 
v_fst_623_ = lean_ctor_get(v___y_622_, 0);
v___x_624_ = lean_unbox(v_fst_623_);
if (v___x_624_ == 0)
{
lean_object* v_snd_625_; 
v_snd_625_ = lean_ctor_get(v___y_622_, 1);
lean_inc(v_snd_625_);
lean_dec_ref(v___y_622_);
v___y_612_ = v___y_620_;
v___y_613_ = v___y_621_;
v_snd_614_ = v_snd_625_;
goto v___jp_611_;
}
else
{
lean_object* v_snd_626_; uint8_t v___x_627_; 
lean_inc(v_fst_623_);
lean_dec_ref(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec_ref(v___f_610_);
v_snd_626_ = lean_ctor_get(v___y_622_, 1);
lean_inc(v_snd_626_);
lean_dec_ref(v___y_622_);
v___x_627_ = lean_unbox(v_fst_623_);
lean_dec(v_fst_623_);
v_fst_561_ = v___x_627_;
v_snd_562_ = v_snd_626_;
goto v___jp_560_;
}
}
v___jp_628_:
{
lean_object* v___x_630_; lean_object* v___f_631_; 
v___x_630_ = lean_box(v___y_629_);
v___f_631_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed), 2, 1);
lean_closure_set(v___f_631_, 0, v___x_630_);
if (lean_obj_tag(v_val_520_) == 0)
{
lean_object* v_type_632_; lean_object* v___x_633_; lean_object* v_mctx_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_type_632_ = lean_ctor_get(v_val_520_, 3);
v___x_633_ = lean_st_ref_get(v___y_499_);
v_mctx_634_ = lean_ctor_get(v___x_633_, 0);
lean_inc_ref_n(v_mctx_634_, 2);
lean_dec(v___x_633_);
v___x_635_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v_mctx_634_);
v___x_637_ = l_Lean_Expr_hasFVar(v_type_632_);
if (v___x_637_ == 0)
{
uint8_t v___x_638_; 
v___x_638_ = l_Lean_Expr_hasMVar(v_type_632_);
if (v___x_638_ == 0)
{
lean_dec_ref_known(v___x_636_, 2);
lean_dec_ref(v___f_631_);
lean_dec_ref(v___f_610_);
v_fst_584_ = v___x_638_;
v_mctx_585_ = v_mctx_634_;
goto v___jp_583_;
}
else
{
lean_object* v___x_639_; 
lean_dec_ref(v_mctx_634_);
lean_inc_ref(v_type_632_);
v___x_639_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_632_, v___x_636_);
v___y_601_ = v___x_639_;
goto v___jp_600_;
}
}
else
{
lean_object* v___x_640_; 
lean_dec_ref(v_mctx_634_);
lean_inc_ref(v_type_632_);
v___x_640_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_632_, v___x_636_);
v___y_601_ = v___x_640_;
goto v___jp_600_;
}
}
else
{
uint8_t v_nondep_641_; 
v_nondep_641_ = lean_ctor_get_uint8(v_val_520_, sizeof(void*)*5);
if (v_nondep_641_ == 0)
{
lean_object* v_type_642_; lean_object* v_value_643_; lean_object* v___x_644_; lean_object* v_mctx_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v_type_642_ = lean_ctor_get(v_val_520_, 3);
v_value_643_ = lean_ctor_get(v_val_520_, 4);
v___x_644_ = lean_st_ref_get(v___y_499_);
v_mctx_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc_ref(v_mctx_645_);
lean_dec(v___x_644_);
v___x_646_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
lean_ctor_set(v___x_647_, 1, v_mctx_645_);
v___x_648_ = l_Lean_Expr_hasFVar(v_type_642_);
if (v___x_648_ == 0)
{
uint8_t v___x_649_; 
v___x_649_ = l_Lean_Expr_hasMVar(v_type_642_);
if (v___x_649_ == 0)
{
lean_inc_ref(v_value_643_);
v___y_612_ = v_value_643_;
v___y_613_ = v___f_631_;
v_snd_614_ = v___x_647_;
goto v___jp_611_;
}
else
{
lean_object* v___x_650_; 
lean_inc_ref(v_type_642_);
lean_inc_ref(v___f_631_);
lean_inc_ref(v___f_610_);
v___x_650_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_642_, v___x_647_);
lean_inc_ref(v_value_643_);
v___y_620_ = v_value_643_;
v___y_621_ = v___f_631_;
v___y_622_ = v___x_650_;
goto v___jp_619_;
}
}
else
{
lean_object* v___x_651_; 
lean_inc_ref(v_type_642_);
lean_inc_ref(v___f_631_);
lean_inc_ref(v___f_610_);
v___x_651_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_642_, v___x_647_);
lean_inc_ref(v_value_643_);
v___y_620_ = v_value_643_;
v___y_621_ = v___f_631_;
v___y_622_ = v___x_651_;
goto v___jp_619_;
}
}
else
{
lean_object* v_type_652_; lean_object* v___x_653_; lean_object* v_mctx_654_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v_type_652_ = lean_ctor_get(v_val_520_, 3);
v___x_653_ = lean_st_ref_get(v___y_499_);
v_mctx_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc_ref_n(v_mctx_654_, 2);
lean_dec(v___x_653_);
v___x_655_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set(v___x_656_, 1, v_mctx_654_);
v___x_657_ = l_Lean_Expr_hasFVar(v_type_652_);
if (v___x_657_ == 0)
{
uint8_t v___x_658_; 
v___x_658_ = l_Lean_Expr_hasMVar(v_type_652_);
if (v___x_658_ == 0)
{
lean_dec_ref_known(v___x_656_, 2);
lean_dec_ref(v___f_631_);
lean_dec_ref(v___f_610_);
v_fst_538_ = v___x_658_;
v_mctx_539_ = v_mctx_654_;
goto v___jp_537_;
}
else
{
lean_object* v___x_659_; 
lean_dec_ref(v_mctx_654_);
lean_inc_ref(v_type_652_);
v___x_659_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_652_, v___x_656_);
v___y_555_ = v___x_659_;
goto v___jp_554_;
}
}
else
{
lean_object* v___x_660_; 
lean_dec_ref(v_mctx_654_);
lean_inc_ref(v_type_652_);
v___x_660_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_610_, v___f_631_, v_type_652_, v___x_656_);
v___y_555_ = v___x_660_;
goto v___jp_554_;
}
}
}
}
}
else
{
lean_dec(v___x_530_);
goto v___jp_526_;
}
}
else
{
lean_dec(v___x_530_);
goto v___jp_526_;
}
}
else
{
lean_object* v___x_662_; 
lean_dec(v___x_530_);
lean_del_object(v___x_524_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v_fst_521_);
lean_ctor_set(v___x_662_, 1, v_snd_522_);
v_a_511_ = v___x_662_;
goto v___jp_510_;
}
v___jp_526_:
{
lean_object* v___x_528_; 
if (v_isShared_525_ == 0)
{
v___x_528_ = v___x_524_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_fst_521_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_snd_522_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
v_a_511_ = v___x_528_;
goto v___jp_510_;
}
}
v___jp_531_:
{
if (v_a_532_ == 0)
{
lean_object* v___x_533_; 
lean_dec(v___x_530_);
v___x_533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_533_, 0, v_fst_521_);
lean_ctor_set(v___x_533_, 1, v_snd_522_);
v_a_511_ = v___x_533_;
goto v___jp_510_;
}
else
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
lean_inc(v___x_530_);
v___x_534_ = l_Lean_FVarIdSet_insert(v_snd_522_, v___x_530_);
v___x_535_ = l_Lean_FVarIdSet_insert(v_fst_521_, v___x_530_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
lean_ctor_set(v___x_536_, 1, v___x_534_);
v_a_511_ = v___x_536_;
goto v___jp_510_;
}
}
v___jp_537_:
{
lean_object* v___x_540_; lean_object* v_cache_541_; lean_object* v_zetaDeltaFVarIds_542_; lean_object* v_postponed_543_; lean_object* v_diag_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_552_; 
v___x_540_ = lean_st_ref_take(v___y_499_);
v_cache_541_ = lean_ctor_get(v___x_540_, 1);
v_zetaDeltaFVarIds_542_ = lean_ctor_get(v___x_540_, 2);
v_postponed_543_ = lean_ctor_get(v___x_540_, 3);
v_diag_544_ = lean_ctor_get(v___x_540_, 4);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_552_ == 0)
{
lean_object* v_unused_553_; 
v_unused_553_ = lean_ctor_get(v___x_540_, 0);
lean_dec(v_unused_553_);
v___x_546_ = v___x_540_;
v_isShared_547_ = v_isSharedCheck_552_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_diag_544_);
lean_inc(v_postponed_543_);
lean_inc(v_zetaDeltaFVarIds_542_);
lean_inc(v_cache_541_);
lean_dec(v___x_540_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_552_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_549_; 
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 0, v_mctx_539_);
v___x_549_ = v___x_546_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_mctx_539_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_cache_541_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_zetaDeltaFVarIds_542_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_postponed_543_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v_diag_544_);
v___x_549_ = v_reuseFailAlloc_551_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
lean_object* v___x_550_; 
v___x_550_ = lean_st_ref_put(v___y_499_, v___x_549_);
v_a_532_ = v_fst_538_;
goto v___jp_531_;
}
}
}
v___jp_554_:
{
lean_object* v_snd_556_; lean_object* v_fst_557_; lean_object* v_mctx_558_; uint8_t v___x_559_; 
v_snd_556_ = lean_ctor_get(v___y_555_, 1);
lean_inc(v_snd_556_);
v_fst_557_ = lean_ctor_get(v___y_555_, 0);
lean_inc(v_fst_557_);
lean_dec_ref(v___y_555_);
v_mctx_558_ = lean_ctor_get(v_snd_556_, 1);
lean_inc_ref(v_mctx_558_);
lean_dec(v_snd_556_);
v___x_559_ = lean_unbox(v_fst_557_);
lean_dec(v_fst_557_);
v_fst_538_ = v___x_559_;
v_mctx_539_ = v_mctx_558_;
goto v___jp_537_;
}
v___jp_560_:
{
lean_object* v_mctx_563_; lean_object* v___x_564_; lean_object* v_cache_565_; lean_object* v_zetaDeltaFVarIds_566_; lean_object* v_postponed_567_; lean_object* v_diag_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_576_; 
v_mctx_563_ = lean_ctor_get(v_snd_562_, 1);
lean_inc_ref(v_mctx_563_);
lean_dec_ref(v_snd_562_);
v___x_564_ = lean_st_ref_take(v___y_499_);
v_cache_565_ = lean_ctor_get(v___x_564_, 1);
v_zetaDeltaFVarIds_566_ = lean_ctor_get(v___x_564_, 2);
v_postponed_567_ = lean_ctor_get(v___x_564_, 3);
v_diag_568_ = lean_ctor_get(v___x_564_, 4);
v_isSharedCheck_576_ = !lean_is_exclusive(v___x_564_);
if (v_isSharedCheck_576_ == 0)
{
lean_object* v_unused_577_; 
v_unused_577_ = lean_ctor_get(v___x_564_, 0);
lean_dec(v_unused_577_);
v___x_570_ = v___x_564_;
v_isShared_571_ = v_isSharedCheck_576_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_diag_568_);
lean_inc(v_postponed_567_);
lean_inc(v_zetaDeltaFVarIds_566_);
lean_inc(v_cache_565_);
lean_dec(v___x_564_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_576_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 0, v_mctx_563_);
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_mctx_563_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_cache_565_);
lean_ctor_set(v_reuseFailAlloc_575_, 2, v_zetaDeltaFVarIds_566_);
lean_ctor_set(v_reuseFailAlloc_575_, 3, v_postponed_567_);
lean_ctor_set(v_reuseFailAlloc_575_, 4, v_diag_568_);
v___x_573_ = v_reuseFailAlloc_575_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_574_; 
v___x_574_ = lean_st_ref_put(v___y_499_, v___x_573_);
v_a_532_ = v_fst_561_;
goto v___jp_531_;
}
}
}
v___jp_578_:
{
lean_object* v_fst_580_; lean_object* v_snd_581_; uint8_t v___x_582_; 
v_fst_580_ = lean_ctor_get(v___y_579_, 0);
lean_inc(v_fst_580_);
v_snd_581_ = lean_ctor_get(v___y_579_, 1);
lean_inc(v_snd_581_);
lean_dec_ref(v___y_579_);
v___x_582_ = lean_unbox(v_fst_580_);
lean_dec(v_fst_580_);
v_fst_561_ = v___x_582_;
v_snd_562_ = v_snd_581_;
goto v___jp_560_;
}
v___jp_583_:
{
lean_object* v___x_586_; lean_object* v_cache_587_; lean_object* v_zetaDeltaFVarIds_588_; lean_object* v_postponed_589_; lean_object* v_diag_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_598_; 
v___x_586_ = lean_st_ref_take(v___y_499_);
v_cache_587_ = lean_ctor_get(v___x_586_, 1);
v_zetaDeltaFVarIds_588_ = lean_ctor_get(v___x_586_, 2);
v_postponed_589_ = lean_ctor_get(v___x_586_, 3);
v_diag_590_ = lean_ctor_get(v___x_586_, 4);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_586_);
if (v_isSharedCheck_598_ == 0)
{
lean_object* v_unused_599_; 
v_unused_599_ = lean_ctor_get(v___x_586_, 0);
lean_dec(v_unused_599_);
v___x_592_ = v___x_586_;
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_diag_590_);
lean_inc(v_postponed_589_);
lean_inc(v_zetaDeltaFVarIds_588_);
lean_inc(v_cache_587_);
lean_dec(v___x_586_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v___x_595_; 
if (v_isShared_593_ == 0)
{
lean_ctor_set(v___x_592_, 0, v_mctx_585_);
v___x_595_ = v___x_592_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_mctx_585_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_cache_587_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v_zetaDeltaFVarIds_588_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v_postponed_589_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v_diag_590_);
v___x_595_ = v_reuseFailAlloc_597_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v___x_596_; 
v___x_596_ = lean_st_ref_put(v___y_499_, v___x_595_);
v_a_532_ = v_fst_584_;
goto v___jp_531_;
}
}
}
v___jp_600_:
{
lean_object* v_snd_602_; lean_object* v_fst_603_; lean_object* v_mctx_604_; uint8_t v___x_605_; 
v_snd_602_ = lean_ctor_get(v___y_601_, 1);
lean_inc(v_snd_602_);
v_fst_603_ = lean_ctor_get(v___y_601_, 0);
lean_inc(v_fst_603_);
lean_dec_ref(v___y_601_);
v_mctx_604_ = lean_ctor_get(v_snd_602_, 1);
lean_inc_ref(v_mctx_604_);
lean_dec(v_snd_602_);
v___x_605_ = lean_unbox(v_fst_603_);
lean_dec(v_fst_603_);
v_fst_584_ = v___x_605_;
v_mctx_585_ = v_mctx_604_;
goto v___jp_583_;
}
}
}
else
{
v_a_511_ = v_snd_505_;
goto v___jp_510_;
}
v___jp_510_:
{
lean_object* v___x_513_; 
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 1, v_a_511_);
lean_ctor_set(v___x_507_, 0, v___x_509_);
v___x_513_ = v___x_507_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_a_511_);
v___x_513_ = v_reuseFailAlloc_518_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
size_t v___x_514_; size_t v___x_515_; 
v___x_514_ = ((size_t)1ULL);
v___x_515_ = lean_usize_add(v_i_496_, v___x_514_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg(v_forbidden_492_, v_ignoreLetDecls_493_, v_as_494_, v_sz_495_, v___x_515_, v___x_513_, v___y_499_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___boxed(lean_object* v_forbidden_666_, lean_object* v_ignoreLetDecls_667_, lean_object* v_as_668_, lean_object* v_sz_669_, lean_object* v_i_670_, lean_object* v_b_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_677_; size_t v_sz_boxed_678_; size_t v_i_boxed_679_; lean_object* v_res_680_; 
v_ignoreLetDecls_boxed_677_ = lean_unbox(v_ignoreLetDecls_667_);
v_sz_boxed_678_ = lean_unbox_usize(v_sz_669_);
lean_dec(v_sz_669_);
v_i_boxed_679_ = lean_unbox_usize(v_i_670_);
lean_dec(v_i_670_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1(v_forbidden_666_, v_ignoreLetDecls_boxed_677_, v_as_668_, v_sz_boxed_678_, v_i_boxed_679_, v_b_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec_ref(v_as_668_);
lean_dec(v_forbidden_666_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_forbidden_681_, uint8_t v_ignoreLetDecls_682_, lean_object* v_as_683_, size_t v_sz_684_, size_t v_i_685_, lean_object* v_b_686_, lean_object* v___y_687_){
_start:
{
uint8_t v___x_689_; 
v___x_689_ = lean_usize_dec_lt(v_i_685_, v_sz_684_);
if (v___x_689_ == 0)
{
uint8_t v_tag_690_; 
v_tag_690_ = 0;
struct lean_results_1 _res = {v_b_686_, v_tag_690_};
return _res;
}
else
{
lean_object* v_snd_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_850_; 
v_snd_691_ = lean_ctor_get(v_b_686_, 1);
v_isSharedCheck_850_ = !lean_is_exclusive(v_b_686_);
if (v_isSharedCheck_850_ == 0)
{
lean_object* v_unused_851_; 
v_unused_851_ = lean_ctor_get(v_b_686_, 0);
lean_dec(v_unused_851_);
v___x_693_ = v_b_686_;
v_isShared_694_ = v_isSharedCheck_850_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_snd_691_);
lean_dec(v_b_686_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_850_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v_a_697_; lean_object* v_a_705_; 
v___x_695_ = lean_box(0);
v_a_705_ = lean_array_uget_borrowed(v_as_683_, v_i_685_);
if (!lean_is_scalar(v_a_705_))
{
lean_object* v_val_706_; lean_object* v_fst_707_; lean_object* v_snd_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_849_; 
v_val_706_ = lean_ctor_get(v_a_705_, 0);
v_fst_707_ = lean_ctor_get(v_snd_691_, 0);
v_snd_708_ = lean_ctor_get(v_snd_691_, 1);
v_isSharedCheck_849_ = !lean_is_exclusive(v_snd_691_);
if (v_isSharedCheck_849_ == 0)
{
v___x_710_ = v_snd_691_;
v_isShared_711_ = v_isSharedCheck_849_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_snd_708_);
lean_inc(v_fst_707_);
lean_dec(v_snd_691_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_849_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_716_; uint8_t v_a_718_; uint8_t v_fst_724_; lean_object* v_mctx_725_; lean_object* v___y_741_; uint8_t v_fst_747_; lean_object* v_snd_748_; lean_object* v___y_765_; uint8_t v_fst_770_; lean_object* v_mctx_771_; lean_object* v___y_787_; uint8_t v___x_792_; 
v___x_716_ = l_Lean_LocalDecl_fvarId(v_val_706_);
v___x_792_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v___x_716_, v_forbidden_681_);
if (v___x_792_ == 0)
{
uint8_t v___x_793_; 
v___x_793_ = l_Lean_LocalDecl_isAuxDecl(v_val_706_);
if (v___x_793_ == 0)
{
uint8_t v___x_794_; uint8_t v___x_795_; 
v___x_794_ = l_Lean_LocalDecl_binderInfo(v_val_706_);
v___x_795_ = l_Lean_BinderInfo_isInstImplicit(v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___f_796_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v_snd_800_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; uint8_t v___y_815_; 
lean_inc(v_fst_707_);
v___f_796_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_796_, 0, v_fst_707_);
if (v_ignoreLetDecls_682_ == 0)
{
lean_del_object(v___x_710_);
v___y_815_ = v___x_792_;
goto v___jp_814_;
}
else
{
uint8_t v___x_847_; 
v___x_847_ = l_Lean_LocalDecl_isLet(v_val_706_, v___x_792_);
if (v___x_847_ == 0)
{
lean_del_object(v___x_710_);
v___y_815_ = v___x_847_;
goto v___jp_814_;
}
else
{
lean_dec_ref(v___f_796_);
lean_dec(v___x_716_);
goto v___jp_712_;
}
}
v___jp_797_:
{
uint8_t v___x_801_; 
v___x_801_ = l_Lean_Expr_hasFVar(v___y_798_);
if (v___x_801_ == 0)
{
uint8_t v___x_802_; 
v___x_802_ = l_Lean_Expr_hasMVar(v___y_798_);
if (v___x_802_ == 0)
{
lean_dec_ref(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec_ref(v___f_796_);
v_fst_747_ = v___x_802_;
v_snd_748_ = v_snd_800_;
goto v___jp_746_;
}
else
{
lean_object* v___x_803_; 
v___x_803_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___y_799_, v___y_798_, v_snd_800_);
v___y_765_ = v___x_803_;
goto v___jp_764_;
}
}
else
{
lean_object* v___x_804_; 
v___x_804_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___y_799_, v___y_798_, v_snd_800_);
v___y_765_ = v___x_804_;
goto v___jp_764_;
}
}
v___jp_805_:
{
lean_object* v_fst_809_; uint8_t v___x_810_; 
v_fst_809_ = lean_ctor_get(v___y_808_, 0);
v___x_810_ = lean_unbox(v_fst_809_);
if (v___x_810_ == 0)
{
lean_object* v_snd_811_; 
v_snd_811_ = lean_ctor_get(v___y_808_, 1);
lean_inc(v_snd_811_);
lean_dec_ref(v___y_808_);
v___y_798_ = v___y_806_;
v___y_799_ = v___y_807_;
v_snd_800_ = v_snd_811_;
goto v___jp_797_;
}
else
{
lean_object* v_snd_812_; uint8_t v___x_813_; 
lean_inc(v_fst_809_);
lean_dec_ref(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec_ref(v___f_796_);
v_snd_812_ = lean_ctor_get(v___y_808_, 1);
lean_inc(v_snd_812_);
lean_dec_ref(v___y_808_);
v___x_813_ = lean_unbox(v_fst_809_);
lean_dec(v_fst_809_);
v_fst_747_ = v___x_813_;
v_snd_748_ = v_snd_812_;
goto v___jp_746_;
}
}
v___jp_814_:
{
lean_object* v___x_816_; lean_object* v___f_817_; 
v___x_816_ = lean_box(v___y_815_);
v___f_817_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed), 2, 1);
lean_closure_set(v___f_817_, 0, v___x_816_);
if (lean_obj_tag(v_val_706_) == 0)
{
lean_object* v_type_818_; lean_object* v___x_819_; lean_object* v_mctx_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
v_type_818_ = lean_ctor_get(v_val_706_, 3);
v___x_819_ = lean_st_ref_get(v___y_687_);
v_mctx_820_ = lean_ctor_get(v___x_819_, 0);
lean_inc_ref_n(v_mctx_820_, 2);
lean_dec(v___x_819_);
v___x_821_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
lean_ctor_set(v___x_822_, 1, v_mctx_820_);
v___x_823_ = l_Lean_Expr_hasFVar(v_type_818_);
if (v___x_823_ == 0)
{
uint8_t v___x_824_; 
v___x_824_ = l_Lean_Expr_hasMVar(v_type_818_);
if (v___x_824_ == 0)
{
lean_dec_ref_known(v___x_822_, 2);
lean_dec_ref(v___f_817_);
lean_dec_ref(v___f_796_);
v_fst_770_ = v___x_824_;
v_mctx_771_ = v_mctx_820_;
goto v___jp_769_;
}
else
{
lean_object* v___x_825_; 
lean_dec_ref(v_mctx_820_);
lean_inc_ref(v_type_818_);
v___x_825_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_818_, v___x_822_);
v___y_787_ = v___x_825_;
goto v___jp_786_;
}
}
else
{
lean_object* v___x_826_; 
lean_dec_ref(v_mctx_820_);
lean_inc_ref(v_type_818_);
v___x_826_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_818_, v___x_822_);
v___y_787_ = v___x_826_;
goto v___jp_786_;
}
}
else
{
uint8_t v_nondep_827_; 
v_nondep_827_ = lean_ctor_get_uint8(v_val_706_, sizeof(void*)*5);
if (v_nondep_827_ == 0)
{
lean_object* v_type_828_; lean_object* v_value_829_; lean_object* v___x_830_; lean_object* v_mctx_831_; lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v_type_828_ = lean_ctor_get(v_val_706_, 3);
v_value_829_ = lean_ctor_get(v_val_706_, 4);
v___x_830_ = lean_st_ref_get(v___y_687_);
v_mctx_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc_ref(v_mctx_831_);
lean_dec(v___x_830_);
v___x_832_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v_mctx_831_);
v___x_834_ = l_Lean_Expr_hasFVar(v_type_828_);
if (v___x_834_ == 0)
{
uint8_t v___x_835_; 
v___x_835_ = l_Lean_Expr_hasMVar(v_type_828_);
if (v___x_835_ == 0)
{
lean_inc_ref(v_value_829_);
v___y_798_ = v_value_829_;
v___y_799_ = v___f_817_;
v_snd_800_ = v___x_833_;
goto v___jp_797_;
}
else
{
lean_object* v___x_836_; 
lean_inc_ref(v_type_828_);
lean_inc_ref(v___f_817_);
lean_inc_ref(v___f_796_);
v___x_836_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_828_, v___x_833_);
lean_inc_ref(v_value_829_);
v___y_806_ = v_value_829_;
v___y_807_ = v___f_817_;
v___y_808_ = v___x_836_;
goto v___jp_805_;
}
}
else
{
lean_object* v___x_837_; 
lean_inc_ref(v_type_828_);
lean_inc_ref(v___f_817_);
lean_inc_ref(v___f_796_);
v___x_837_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_828_, v___x_833_);
lean_inc_ref(v_value_829_);
v___y_806_ = v_value_829_;
v___y_807_ = v___f_817_;
v___y_808_ = v___x_837_;
goto v___jp_805_;
}
}
else
{
lean_object* v_type_838_; lean_object* v___x_839_; lean_object* v_mctx_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v_type_838_ = lean_ctor_get(v_val_706_, 3);
v___x_839_ = lean_st_ref_get(v___y_687_);
v_mctx_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc_ref_n(v_mctx_840_, 2);
lean_dec(v___x_839_);
v___x_841_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v_mctx_840_);
v___x_843_ = l_Lean_Expr_hasFVar(v_type_838_);
if (v___x_843_ == 0)
{
uint8_t v___x_844_; 
v___x_844_ = l_Lean_Expr_hasMVar(v_type_838_);
if (v___x_844_ == 0)
{
lean_dec_ref_known(v___x_842_, 2);
lean_dec_ref(v___f_817_);
lean_dec_ref(v___f_796_);
v_fst_724_ = v___x_844_;
v_mctx_725_ = v_mctx_840_;
goto v___jp_723_;
}
else
{
lean_object* v___x_845_; 
lean_dec_ref(v_mctx_840_);
lean_inc_ref(v_type_838_);
v___x_845_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_838_, v___x_842_);
v___y_741_ = v___x_845_;
goto v___jp_740_;
}
}
else
{
lean_object* v___x_846_; 
lean_dec_ref(v_mctx_840_);
lean_inc_ref(v_type_838_);
v___x_846_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_796_, v___f_817_, v_type_838_, v___x_842_);
v___y_741_ = v___x_846_;
goto v___jp_740_;
}
}
}
}
}
else
{
lean_dec(v___x_716_);
goto v___jp_712_;
}
}
else
{
lean_dec(v___x_716_);
goto v___jp_712_;
}
}
else
{
lean_object* v___x_848_; 
lean_dec(v___x_716_);
lean_del_object(v___x_710_);
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v_fst_707_);
lean_ctor_set(v___x_848_, 1, v_snd_708_);
v_a_697_ = v___x_848_;
goto v___jp_696_;
}
v___jp_712_:
{
lean_object* v___x_714_; 
if (v_isShared_711_ == 0)
{
v___x_714_ = v___x_710_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_fst_707_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_snd_708_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
v_a_697_ = v___x_714_;
goto v___jp_696_;
}
}
v___jp_717_:
{
if (v_a_718_ == 0)
{
lean_object* v___x_719_; 
lean_dec(v___x_716_);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v_fst_707_);
lean_ctor_set(v___x_719_, 1, v_snd_708_);
v_a_697_ = v___x_719_;
goto v___jp_696_;
}
else
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
lean_inc(v___x_716_);
v___x_720_ = l_Lean_FVarIdSet_insert(v_snd_708_, v___x_716_);
v___x_721_ = l_Lean_FVarIdSet_insert(v_fst_707_, v___x_716_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v___x_720_);
v_a_697_ = v___x_722_;
goto v___jp_696_;
}
}
v___jp_723_:
{
lean_object* v___x_726_; lean_object* v_cache_727_; lean_object* v_zetaDeltaFVarIds_728_; lean_object* v_postponed_729_; lean_object* v_diag_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_738_; 
v___x_726_ = lean_st_ref_take(v___y_687_);
v_cache_727_ = lean_ctor_get(v___x_726_, 1);
v_zetaDeltaFVarIds_728_ = lean_ctor_get(v___x_726_, 2);
v_postponed_729_ = lean_ctor_get(v___x_726_, 3);
v_diag_730_ = lean_ctor_get(v___x_726_, 4);
v_isSharedCheck_738_ = !lean_is_exclusive(v___x_726_);
if (v_isSharedCheck_738_ == 0)
{
lean_object* v_unused_739_; 
v_unused_739_ = lean_ctor_get(v___x_726_, 0);
lean_dec(v_unused_739_);
v___x_732_ = v___x_726_;
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_diag_730_);
lean_inc(v_postponed_729_);
lean_inc(v_zetaDeltaFVarIds_728_);
lean_inc(v_cache_727_);
lean_dec(v___x_726_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_735_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 0, v_mctx_725_);
v___x_735_ = v___x_732_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_mctx_725_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_cache_727_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_zetaDeltaFVarIds_728_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v_postponed_729_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v_diag_730_);
v___x_735_ = v_reuseFailAlloc_737_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
lean_object* v___x_736_; 
v___x_736_ = lean_st_ref_put(v___y_687_, v___x_735_);
v_a_718_ = v_fst_724_;
goto v___jp_717_;
}
}
}
v___jp_740_:
{
lean_object* v_snd_742_; lean_object* v_fst_743_; lean_object* v_mctx_744_; uint8_t v___x_745_; 
v_snd_742_ = lean_ctor_get(v___y_741_, 1);
lean_inc(v_snd_742_);
v_fst_743_ = lean_ctor_get(v___y_741_, 0);
lean_inc(v_fst_743_);
lean_dec_ref(v___y_741_);
v_mctx_744_ = lean_ctor_get(v_snd_742_, 1);
lean_inc_ref(v_mctx_744_);
lean_dec(v_snd_742_);
v___x_745_ = lean_unbox(v_fst_743_);
lean_dec(v_fst_743_);
v_fst_724_ = v___x_745_;
v_mctx_725_ = v_mctx_744_;
goto v___jp_723_;
}
v___jp_746_:
{
lean_object* v_mctx_749_; lean_object* v___x_750_; lean_object* v_cache_751_; lean_object* v_zetaDeltaFVarIds_752_; lean_object* v_postponed_753_; lean_object* v_diag_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_762_; 
v_mctx_749_ = lean_ctor_get(v_snd_748_, 1);
lean_inc_ref(v_mctx_749_);
lean_dec_ref(v_snd_748_);
v___x_750_ = lean_st_ref_take(v___y_687_);
v_cache_751_ = lean_ctor_get(v___x_750_, 1);
v_zetaDeltaFVarIds_752_ = lean_ctor_get(v___x_750_, 2);
v_postponed_753_ = lean_ctor_get(v___x_750_, 3);
v_diag_754_ = lean_ctor_get(v___x_750_, 4);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_762_ == 0)
{
lean_object* v_unused_763_; 
v_unused_763_ = lean_ctor_get(v___x_750_, 0);
lean_dec(v_unused_763_);
v___x_756_ = v___x_750_;
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_diag_754_);
lean_inc(v_postponed_753_);
lean_inc(v_zetaDeltaFVarIds_752_);
lean_inc(v_cache_751_);
lean_dec(v___x_750_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v_mctx_749_);
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_mctx_749_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_cache_751_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_zetaDeltaFVarIds_752_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_postponed_753_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v_diag_754_);
v___x_759_ = v_reuseFailAlloc_761_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; 
v___x_760_ = lean_st_ref_put(v___y_687_, v___x_759_);
v_a_718_ = v_fst_747_;
goto v___jp_717_;
}
}
}
v___jp_764_:
{
lean_object* v_fst_766_; lean_object* v_snd_767_; uint8_t v___x_768_; 
v_fst_766_ = lean_ctor_get(v___y_765_, 0);
lean_inc(v_fst_766_);
v_snd_767_ = lean_ctor_get(v___y_765_, 1);
lean_inc(v_snd_767_);
lean_dec_ref(v___y_765_);
v___x_768_ = lean_unbox(v_fst_766_);
lean_dec(v_fst_766_);
v_fst_747_ = v___x_768_;
v_snd_748_ = v_snd_767_;
goto v___jp_746_;
}
v___jp_769_:
{
lean_object* v___x_772_; lean_object* v_cache_773_; lean_object* v_zetaDeltaFVarIds_774_; lean_object* v_postponed_775_; lean_object* v_diag_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_784_; 
v___x_772_ = lean_st_ref_take(v___y_687_);
v_cache_773_ = lean_ctor_get(v___x_772_, 1);
v_zetaDeltaFVarIds_774_ = lean_ctor_get(v___x_772_, 2);
v_postponed_775_ = lean_ctor_get(v___x_772_, 3);
v_diag_776_ = lean_ctor_get(v___x_772_, 4);
v_isSharedCheck_784_ = !lean_is_exclusive(v___x_772_);
if (v_isSharedCheck_784_ == 0)
{
lean_object* v_unused_785_; 
v_unused_785_ = lean_ctor_get(v___x_772_, 0);
lean_dec(v_unused_785_);
v___x_778_ = v___x_772_;
v_isShared_779_ = v_isSharedCheck_784_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_diag_776_);
lean_inc(v_postponed_775_);
lean_inc(v_zetaDeltaFVarIds_774_);
lean_inc(v_cache_773_);
lean_dec(v___x_772_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_784_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_781_; 
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 0, v_mctx_771_);
v___x_781_ = v___x_778_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_mctx_771_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_cache_773_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_zetaDeltaFVarIds_774_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_postponed_775_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v_diag_776_);
v___x_781_ = v_reuseFailAlloc_783_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_782_; 
v___x_782_ = lean_st_ref_put(v___y_687_, v___x_781_);
v_a_718_ = v_fst_770_;
goto v___jp_717_;
}
}
}
v___jp_786_:
{
lean_object* v_snd_788_; lean_object* v_fst_789_; lean_object* v_mctx_790_; uint8_t v___x_791_; 
v_snd_788_ = lean_ctor_get(v___y_787_, 1);
lean_inc(v_snd_788_);
v_fst_789_ = lean_ctor_get(v___y_787_, 0);
lean_inc(v_fst_789_);
lean_dec_ref(v___y_787_);
v_mctx_790_ = lean_ctor_get(v_snd_788_, 1);
lean_inc_ref(v_mctx_790_);
lean_dec(v_snd_788_);
v___x_791_ = lean_unbox(v_fst_789_);
lean_dec(v_fst_789_);
v_fst_770_ = v___x_791_;
v_mctx_771_ = v_mctx_790_;
goto v___jp_769_;
}
}
}
else
{
v_a_697_ = v_snd_691_;
goto v___jp_696_;
}
v___jp_696_:
{
lean_object* v___x_699_; 
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 1, v_a_697_);
lean_ctor_set(v___x_693_, 0, v___x_695_);
v___x_699_ = v___x_693_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_a_697_);
v___x_699_ = v_reuseFailAlloc_704_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
size_t v___x_700_; size_t v___x_701_; 
v___x_700_ = ((size_t)1ULL);
v___x_701_ = lean_usize_add(v_i_685_, v___x_700_);
v_i_685_ = v___x_701_;
v_b_686_ = v___x_699_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_forbidden_852_, lean_object* v_ignoreLetDecls_853_, lean_object* v_as_854_, lean_object* v_sz_855_, lean_object* v_i_856_, lean_object* v_b_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_860_; size_t v_sz_boxed_861_; size_t v_i_boxed_862_; lean_object* v_res_863_; 
v_ignoreLetDecls_boxed_860_ = lean_unbox(v_ignoreLetDecls_853_);
v_sz_boxed_861_ = lean_unbox_usize(v_sz_855_);
lean_dec(v_sz_855_);
v_i_boxed_862_ = lean_unbox_usize(v_i_856_);
lean_dec(v_i_856_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg(v_forbidden_852_, v_ignoreLetDecls_boxed_860_, v_as_854_, v_sz_boxed_861_, v_i_boxed_862_, v_b_857_, v___y_858_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v_as_854_);
lean_dec(v_forbidden_852_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2(lean_object* v_forbidden_864_, uint8_t v_ignoreLetDecls_865_, lean_object* v_as_866_, size_t v_sz_867_, size_t v_i_868_, lean_object* v_b_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
uint8_t v___x_875_; 
v___x_875_ = lean_usize_dec_lt(v_i_868_, v_sz_867_);
if (v___x_875_ == 0)
{
uint8_t v_tag_876_; 
v_tag_876_ = 0;
struct lean_results_1 _res = {v_b_869_, v_tag_876_};
return _res;
}
else
{
lean_object* v_snd_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_1036_; 
v_snd_877_ = lean_ctor_get(v_b_869_, 1);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_b_869_);
if (v_isSharedCheck_1036_ == 0)
{
lean_object* v_unused_1037_; 
v_unused_1037_ = lean_ctor_get(v_b_869_, 0);
lean_dec(v_unused_1037_);
v___x_879_ = v_b_869_;
v_isShared_880_ = v_isSharedCheck_1036_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_snd_877_);
lean_dec(v_b_869_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_1036_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v_a_883_; lean_object* v_a_891_; 
v___x_881_ = lean_box(0);
v_a_891_ = lean_array_uget_borrowed(v_as_866_, v_i_868_);
if (!lean_is_scalar(v_a_891_))
{
lean_object* v_val_892_; lean_object* v_fst_893_; lean_object* v_snd_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_1035_; 
v_val_892_ = lean_ctor_get(v_a_891_, 0);
v_fst_893_ = lean_ctor_get(v_snd_877_, 0);
v_snd_894_ = lean_ctor_get(v_snd_877_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_snd_877_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_896_ = v_snd_877_;
v_isShared_897_ = v_isSharedCheck_1035_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_snd_894_);
lean_inc(v_fst_893_);
lean_dec(v_snd_877_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_1035_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_902_; uint8_t v_a_904_; uint8_t v_fst_910_; lean_object* v_mctx_911_; lean_object* v___y_927_; uint8_t v_fst_933_; lean_object* v_snd_934_; lean_object* v___y_951_; uint8_t v_fst_956_; lean_object* v_mctx_957_; lean_object* v___y_973_; uint8_t v___x_978_; 
v___x_902_ = l_Lean_LocalDecl_fvarId(v_val_892_);
v___x_978_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_GeneralizeVars_0__Lean_Meta_mkGeneralizationForbiddenSet_visit_spec__0___redArg(v___x_902_, v_forbidden_864_);
if (v___x_978_ == 0)
{
uint8_t v___x_979_; 
v___x_979_ = l_Lean_LocalDecl_isAuxDecl(v_val_892_);
if (v___x_979_ == 0)
{
uint8_t v___x_980_; uint8_t v___x_981_; 
v___x_980_ = l_Lean_LocalDecl_binderInfo(v_val_892_);
v___x_981_ = l_Lean_BinderInfo_isInstImplicit(v___x_980_);
if (v___x_981_ == 0)
{
lean_object* v___f_982_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v_snd_986_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; uint8_t v___y_1001_; 
lean_inc(v_fst_893_);
v___f_982_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_982_, 0, v_fst_893_);
if (v_ignoreLetDecls_865_ == 0)
{
lean_del_object(v___x_896_);
v___y_1001_ = v___x_978_;
goto v___jp_1000_;
}
else
{
uint8_t v___x_1033_; 
v___x_1033_ = l_Lean_LocalDecl_isLet(v_val_892_, v___x_978_);
if (v___x_1033_ == 0)
{
lean_del_object(v___x_896_);
v___y_1001_ = v___x_1033_;
goto v___jp_1000_;
}
else
{
lean_dec_ref(v___f_982_);
lean_dec(v___x_902_);
goto v___jp_898_;
}
}
v___jp_983_:
{
uint8_t v___x_987_; 
v___x_987_ = l_Lean_Expr_hasFVar(v___y_985_);
if (v___x_987_ == 0)
{
uint8_t v___x_988_; 
v___x_988_ = l_Lean_Expr_hasMVar(v___y_985_);
if (v___x_988_ == 0)
{
lean_dec_ref(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec_ref(v___f_982_);
v_fst_933_ = v___x_988_;
v_snd_934_ = v_snd_986_;
goto v___jp_932_;
}
else
{
lean_object* v___x_989_; 
v___x_989_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___y_984_, v___y_985_, v_snd_986_);
v___y_951_ = v___x_989_;
goto v___jp_950_;
}
}
else
{
lean_object* v___x_990_; 
v___x_990_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___y_984_, v___y_985_, v_snd_986_);
v___y_951_ = v___x_990_;
goto v___jp_950_;
}
}
v___jp_991_:
{
lean_object* v_fst_995_; uint8_t v___x_996_; 
v_fst_995_ = lean_ctor_get(v___y_994_, 0);
v___x_996_ = lean_unbox(v_fst_995_);
if (v___x_996_ == 0)
{
lean_object* v_snd_997_; 
v_snd_997_ = lean_ctor_get(v___y_994_, 1);
lean_inc(v_snd_997_);
lean_dec_ref(v___y_994_);
v___y_984_ = v___y_992_;
v___y_985_ = v___y_993_;
v_snd_986_ = v_snd_997_;
goto v___jp_983_;
}
else
{
lean_object* v_snd_998_; uint8_t v___x_999_; 
lean_inc(v_fst_995_);
lean_dec_ref(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec_ref(v___f_982_);
v_snd_998_ = lean_ctor_get(v___y_994_, 1);
lean_inc(v_snd_998_);
lean_dec_ref(v___y_994_);
v___x_999_ = lean_unbox(v_fst_995_);
lean_dec(v_fst_995_);
v_fst_933_ = v___x_999_;
v_snd_934_ = v_snd_998_;
goto v___jp_932_;
}
}
v___jp_1000_:
{
lean_object* v___x_1002_; lean_object* v___f_1003_; 
v___x_1002_ = lean_box(v___y_1001_);
v___f_1003_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1003_, 0, v___x_1002_);
if (lean_obj_tag(v_val_892_) == 0)
{
lean_object* v_type_1004_; lean_object* v___x_1005_; lean_object* v_mctx_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v_type_1004_ = lean_ctor_get(v_val_892_, 3);
v___x_1005_ = lean_st_ref_get(v___y_871_);
v_mctx_1006_ = lean_ctor_get(v___x_1005_, 0);
lean_inc_ref_n(v_mctx_1006_, 2);
lean_dec(v___x_1005_);
v___x_1007_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v_mctx_1006_);
v___x_1009_ = l_Lean_Expr_hasFVar(v_type_1004_);
if (v___x_1009_ == 0)
{
uint8_t v___x_1010_; 
v___x_1010_ = l_Lean_Expr_hasMVar(v_type_1004_);
if (v___x_1010_ == 0)
{
lean_dec_ref_known(v___x_1008_, 2);
lean_dec_ref(v___f_1003_);
lean_dec_ref(v___f_982_);
v_fst_956_ = v___x_1010_;
v_mctx_957_ = v_mctx_1006_;
goto v___jp_955_;
}
else
{
lean_object* v___x_1011_; 
lean_dec_ref(v_mctx_1006_);
lean_inc_ref(v_type_1004_);
v___x_1011_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1004_, v___x_1008_);
v___y_973_ = v___x_1011_;
goto v___jp_972_;
}
}
else
{
lean_object* v___x_1012_; 
lean_dec_ref(v_mctx_1006_);
lean_inc_ref(v_type_1004_);
v___x_1012_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1004_, v___x_1008_);
v___y_973_ = v___x_1012_;
goto v___jp_972_;
}
}
else
{
uint8_t v_nondep_1013_; 
v_nondep_1013_ = lean_ctor_get_uint8(v_val_892_, sizeof(void*)*5);
if (v_nondep_1013_ == 0)
{
lean_object* v_type_1014_; lean_object* v_value_1015_; lean_object* v___x_1016_; lean_object* v_mctx_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v_type_1014_ = lean_ctor_get(v_val_892_, 3);
v_value_1015_ = lean_ctor_get(v_val_892_, 4);
v___x_1016_ = lean_st_ref_get(v___y_871_);
v_mctx_1017_ = lean_ctor_get(v___x_1016_, 0);
lean_inc_ref(v_mctx_1017_);
lean_dec(v___x_1016_);
v___x_1018_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1018_);
lean_ctor_set(v___x_1019_, 1, v_mctx_1017_);
v___x_1020_ = l_Lean_Expr_hasFVar(v_type_1014_);
if (v___x_1020_ == 0)
{
uint8_t v___x_1021_; 
v___x_1021_ = l_Lean_Expr_hasMVar(v_type_1014_);
if (v___x_1021_ == 0)
{
lean_inc_ref(v_value_1015_);
v___y_984_ = v___f_1003_;
v___y_985_ = v_value_1015_;
v_snd_986_ = v___x_1019_;
goto v___jp_983_;
}
else
{
lean_object* v___x_1022_; 
lean_inc_ref(v_type_1014_);
lean_inc_ref(v___f_1003_);
lean_inc_ref(v___f_982_);
v___x_1022_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1014_, v___x_1019_);
lean_inc_ref(v_value_1015_);
v___y_992_ = v___f_1003_;
v___y_993_ = v_value_1015_;
v___y_994_ = v___x_1022_;
goto v___jp_991_;
}
}
else
{
lean_object* v___x_1023_; 
lean_inc_ref(v_type_1014_);
lean_inc_ref(v___f_1003_);
lean_inc_ref(v___f_982_);
v___x_1023_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1014_, v___x_1019_);
lean_inc_ref(v_value_1015_);
v___y_992_ = v___f_1003_;
v___y_993_ = v_value_1015_;
v___y_994_ = v___x_1023_;
goto v___jp_991_;
}
}
else
{
lean_object* v_type_1024_; lean_object* v___x_1025_; lean_object* v_mctx_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v_type_1024_ = lean_ctor_get(v_val_892_, 3);
v___x_1025_ = lean_st_ref_get(v___y_871_);
v_mctx_1026_ = lean_ctor_get(v___x_1025_, 0);
lean_inc_ref_n(v_mctx_1026_, 2);
lean_dec(v___x_1025_);
v___x_1027_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
lean_ctor_set(v___x_1028_, 1, v_mctx_1026_);
v___x_1029_ = l_Lean_Expr_hasFVar(v_type_1024_);
if (v___x_1029_ == 0)
{
uint8_t v___x_1030_; 
v___x_1030_ = l_Lean_Expr_hasMVar(v_type_1024_);
if (v___x_1030_ == 0)
{
lean_dec_ref_known(v___x_1028_, 2);
lean_dec_ref(v___f_1003_);
lean_dec_ref(v___f_982_);
v_fst_910_ = v___x_1030_;
v_mctx_911_ = v_mctx_1026_;
goto v___jp_909_;
}
else
{
lean_object* v___x_1031_; 
lean_dec_ref(v_mctx_1026_);
lean_inc_ref(v_type_1024_);
v___x_1031_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1024_, v___x_1028_);
v___y_927_ = v___x_1031_;
goto v___jp_926_;
}
}
else
{
lean_object* v___x_1032_; 
lean_dec_ref(v_mctx_1026_);
lean_inc_ref(v_type_1024_);
v___x_1032_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_982_, v___f_1003_, v_type_1024_, v___x_1028_);
v___y_927_ = v___x_1032_;
goto v___jp_926_;
}
}
}
}
}
else
{
lean_dec(v___x_902_);
goto v___jp_898_;
}
}
else
{
lean_dec(v___x_902_);
goto v___jp_898_;
}
}
else
{
lean_object* v___x_1034_; 
lean_dec(v___x_902_);
lean_del_object(v___x_896_);
v___x_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1034_, 0, v_fst_893_);
lean_ctor_set(v___x_1034_, 1, v_snd_894_);
v_a_883_ = v___x_1034_;
goto v___jp_882_;
}
v___jp_898_:
{
lean_object* v___x_900_; 
if (v_isShared_897_ == 0)
{
v___x_900_ = v___x_896_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_fst_893_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_snd_894_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
v_a_883_ = v___x_900_;
goto v___jp_882_;
}
}
v___jp_903_:
{
if (v_a_904_ == 0)
{
lean_object* v___x_905_; 
lean_dec(v___x_902_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v_fst_893_);
lean_ctor_set(v___x_905_, 1, v_snd_894_);
v_a_883_ = v___x_905_;
goto v___jp_882_;
}
else
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
lean_inc(v___x_902_);
v___x_906_ = l_Lean_FVarIdSet_insert(v_snd_894_, v___x_902_);
v___x_907_ = l_Lean_FVarIdSet_insert(v_fst_893_, v___x_902_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set(v___x_908_, 1, v___x_906_);
v_a_883_ = v___x_908_;
goto v___jp_882_;
}
}
v___jp_909_:
{
lean_object* v___x_912_; lean_object* v_cache_913_; lean_object* v_zetaDeltaFVarIds_914_; lean_object* v_postponed_915_; lean_object* v_diag_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_924_; 
v___x_912_ = lean_st_ref_take(v___y_871_);
v_cache_913_ = lean_ctor_get(v___x_912_, 1);
v_zetaDeltaFVarIds_914_ = lean_ctor_get(v___x_912_, 2);
v_postponed_915_ = lean_ctor_get(v___x_912_, 3);
v_diag_916_ = lean_ctor_get(v___x_912_, 4);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_912_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; 
v_unused_925_ = lean_ctor_get(v___x_912_, 0);
lean_dec(v_unused_925_);
v___x_918_ = v___x_912_;
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_diag_916_);
lean_inc(v_postponed_915_);
lean_inc(v_zetaDeltaFVarIds_914_);
lean_inc(v_cache_913_);
lean_dec(v___x_912_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_921_; 
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v_mctx_911_);
v___x_921_ = v___x_918_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v_mctx_911_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v_cache_913_);
lean_ctor_set(v_reuseFailAlloc_923_, 2, v_zetaDeltaFVarIds_914_);
lean_ctor_set(v_reuseFailAlloc_923_, 3, v_postponed_915_);
lean_ctor_set(v_reuseFailAlloc_923_, 4, v_diag_916_);
v___x_921_ = v_reuseFailAlloc_923_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
lean_object* v___x_922_; 
v___x_922_ = lean_st_ref_put(v___y_871_, v___x_921_);
v_a_904_ = v_fst_910_;
goto v___jp_903_;
}
}
}
v___jp_926_:
{
lean_object* v_snd_928_; lean_object* v_fst_929_; lean_object* v_mctx_930_; uint8_t v___x_931_; 
v_snd_928_ = lean_ctor_get(v___y_927_, 1);
lean_inc(v_snd_928_);
v_fst_929_ = lean_ctor_get(v___y_927_, 0);
lean_inc(v_fst_929_);
lean_dec_ref(v___y_927_);
v_mctx_930_ = lean_ctor_get(v_snd_928_, 1);
lean_inc_ref(v_mctx_930_);
lean_dec(v_snd_928_);
v___x_931_ = lean_unbox(v_fst_929_);
lean_dec(v_fst_929_);
v_fst_910_ = v___x_931_;
v_mctx_911_ = v_mctx_930_;
goto v___jp_909_;
}
v___jp_932_:
{
lean_object* v_mctx_935_; lean_object* v___x_936_; lean_object* v_cache_937_; lean_object* v_zetaDeltaFVarIds_938_; lean_object* v_postponed_939_; lean_object* v_diag_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_948_; 
v_mctx_935_ = lean_ctor_get(v_snd_934_, 1);
lean_inc_ref(v_mctx_935_);
lean_dec_ref(v_snd_934_);
v___x_936_ = lean_st_ref_take(v___y_871_);
v_cache_937_ = lean_ctor_get(v___x_936_, 1);
v_zetaDeltaFVarIds_938_ = lean_ctor_get(v___x_936_, 2);
v_postponed_939_ = lean_ctor_get(v___x_936_, 3);
v_diag_940_ = lean_ctor_get(v___x_936_, 4);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_948_ == 0)
{
lean_object* v_unused_949_; 
v_unused_949_ = lean_ctor_get(v___x_936_, 0);
lean_dec(v_unused_949_);
v___x_942_ = v___x_936_;
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_diag_940_);
lean_inc(v_postponed_939_);
lean_inc(v_zetaDeltaFVarIds_938_);
lean_inc(v_cache_937_);
lean_dec(v___x_936_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_945_; 
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 0, v_mctx_935_);
v___x_945_ = v___x_942_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_mctx_935_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_cache_937_);
lean_ctor_set(v_reuseFailAlloc_947_, 2, v_zetaDeltaFVarIds_938_);
lean_ctor_set(v_reuseFailAlloc_947_, 3, v_postponed_939_);
lean_ctor_set(v_reuseFailAlloc_947_, 4, v_diag_940_);
v___x_945_ = v_reuseFailAlloc_947_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_946_; 
v___x_946_ = lean_st_ref_put(v___y_871_, v___x_945_);
v_a_904_ = v_fst_933_;
goto v___jp_903_;
}
}
}
v___jp_950_:
{
lean_object* v_fst_952_; lean_object* v_snd_953_; uint8_t v___x_954_; 
v_fst_952_ = lean_ctor_get(v___y_951_, 0);
lean_inc(v_fst_952_);
v_snd_953_ = lean_ctor_get(v___y_951_, 1);
lean_inc(v_snd_953_);
lean_dec_ref(v___y_951_);
v___x_954_ = lean_unbox(v_fst_952_);
lean_dec(v_fst_952_);
v_fst_933_ = v___x_954_;
v_snd_934_ = v_snd_953_;
goto v___jp_932_;
}
v___jp_955_:
{
lean_object* v___x_958_; lean_object* v_cache_959_; lean_object* v_zetaDeltaFVarIds_960_; lean_object* v_postponed_961_; lean_object* v_diag_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_970_; 
v___x_958_ = lean_st_ref_take(v___y_871_);
v_cache_959_ = lean_ctor_get(v___x_958_, 1);
v_zetaDeltaFVarIds_960_ = lean_ctor_get(v___x_958_, 2);
v_postponed_961_ = lean_ctor_get(v___x_958_, 3);
v_diag_962_ = lean_ctor_get(v___x_958_, 4);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_970_ == 0)
{
lean_object* v_unused_971_; 
v_unused_971_ = lean_ctor_get(v___x_958_, 0);
lean_dec(v_unused_971_);
v___x_964_ = v___x_958_;
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_diag_962_);
lean_inc(v_postponed_961_);
lean_inc(v_zetaDeltaFVarIds_960_);
lean_inc(v_cache_959_);
lean_dec(v___x_958_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_970_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_967_; 
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 0, v_mctx_957_);
v___x_967_ = v___x_964_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_mctx_957_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_cache_959_);
lean_ctor_set(v_reuseFailAlloc_969_, 2, v_zetaDeltaFVarIds_960_);
lean_ctor_set(v_reuseFailAlloc_969_, 3, v_postponed_961_);
lean_ctor_set(v_reuseFailAlloc_969_, 4, v_diag_962_);
v___x_967_ = v_reuseFailAlloc_969_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
lean_object* v___x_968_; 
v___x_968_ = lean_st_ref_put(v___y_871_, v___x_967_);
v_a_904_ = v_fst_956_;
goto v___jp_903_;
}
}
}
v___jp_972_:
{
lean_object* v_snd_974_; lean_object* v_fst_975_; lean_object* v_mctx_976_; uint8_t v___x_977_; 
v_snd_974_ = lean_ctor_get(v___y_973_, 1);
lean_inc(v_snd_974_);
v_fst_975_ = lean_ctor_get(v___y_973_, 0);
lean_inc(v_fst_975_);
lean_dec_ref(v___y_973_);
v_mctx_976_ = lean_ctor_get(v_snd_974_, 1);
lean_inc_ref(v_mctx_976_);
lean_dec(v_snd_974_);
v___x_977_ = lean_unbox(v_fst_975_);
lean_dec(v_fst_975_);
v_fst_956_ = v___x_977_;
v_mctx_957_ = v_mctx_976_;
goto v___jp_955_;
}
}
}
else
{
v_a_883_ = v_snd_877_;
goto v___jp_882_;
}
v___jp_882_:
{
lean_object* v___x_885_; 
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v_a_883_);
lean_ctor_set(v___x_879_, 0, v___x_881_);
v___x_885_ = v___x_879_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_881_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_a_883_);
v___x_885_ = v_reuseFailAlloc_890_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
size_t v___x_886_; size_t v___x_887_; 
v___x_886_ = ((size_t)1ULL);
v___x_887_ = lean_usize_add(v_i_868_, v___x_886_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg(v_forbidden_864_, v_ignoreLetDecls_865_, v_as_866_, v_sz_867_, v___x_887_, v___x_885_, v___y_871_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2___boxed(lean_object* v_forbidden_1038_, lean_object* v_ignoreLetDecls_1039_, lean_object* v_as_1040_, lean_object* v_sz_1041_, lean_object* v_i_1042_, lean_object* v_b_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1049_; size_t v_sz_boxed_1050_; size_t v_i_boxed_1051_; lean_object* v_res_1052_; 
v_ignoreLetDecls_boxed_1049_ = lean_unbox(v_ignoreLetDecls_1039_);
v_sz_boxed_1050_ = lean_unbox_usize(v_sz_1041_);
lean_dec(v_sz_1041_);
v_i_boxed_1051_ = lean_unbox_usize(v_i_1042_);
lean_dec(v_i_1042_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2(v_forbidden_1038_, v_ignoreLetDecls_boxed_1049_, v_as_1040_, v_sz_boxed_1050_, v_i_boxed_1051_, v_b_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec_ref(v_as_1040_);
lean_dec(v_forbidden_1038_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0(lean_object* v_init_1053_, lean_object* v_forbidden_1054_, uint8_t v_ignoreLetDecls_1055_, lean_object* v_n_1056_, lean_object* v_b_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
if (lean_ptr_tag(v_n_1056_) == 0)
{
lean_object* v_cs_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; size_t v_sz_1066_; size_t v___x_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
v_cs_1063_ = lean_ctor_get(v_n_1056_, 0);
v___x_1064_ = lean_box(0);
v___x_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
lean_ctor_set(v___x_1065_, 1, v_b_1057_);
v_sz_1066_ = lean_array_size(v_cs_1063_);
v___x_1067_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1(v_init_1053_, v_forbidden_1054_, v_ignoreLetDecls_1055_, v_cs_1063_, v_sz_1066_, v___x_1067_, v___x_1065_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
lean_object* v_fst_1070_; 
v_fst_1070_ = lean_ctor_get(v___y_1068_, 0);
if (!lean_is_scalar(v_fst_1070_))
{
lean_object* v_val_1074_; uint8_t v_tag_1075_; 
lean_inc_ref(v_fst_1070_);
lean_dec(v___y_1068_);
v_val_1074_ = lean_ctor_get(v_fst_1070_, 0);
lean_inc(v_val_1074_);
lean_dec_ref_known(v_fst_1070_, 1);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v_val_1074_, v_tag_1075_};
return _res;
}
else
{
lean_object* v_snd_1071_; lean_object* v___x_1072_; uint8_t v_tag_1073_; 
v_snd_1071_ = lean_ctor_get(v___y_1068_, 1);
lean_inc(v_snd_1071_);
lean_dec(v___y_1068_);
v___x_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1072_, 0, v_snd_1071_);
v_tag_1073_ = 0;
struct lean_results_1 _res = {v___x_1072_, v_tag_1073_};
return _res;
}
}
else
{
uint8_t v_tag_1076_; 
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1068_, v_tag_1076_};
return _res;
}
}
else
{
lean_object* v_vs_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; size_t v_sz_1080_; size_t v___x_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
v_vs_1077_ = lean_ctor_get(v_n_1056_, 0);
v___x_1078_ = lean_box(0);
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1078_);
lean_ctor_set(v___x_1079_, 1, v_b_1057_);
v_sz_1080_ = lean_array_size(v_vs_1077_);
v___x_1081_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2(v_forbidden_1054_, v_ignoreLetDecls_1055_, v_vs_1077_, v_sz_1080_, v___x_1081_, v___x_1079_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_object* v_fst_1084_; 
v_fst_1084_ = lean_ctor_get(v___y_1082_, 0);
if (!lean_is_scalar(v_fst_1084_))
{
lean_object* v_val_1088_; uint8_t v_tag_1089_; 
lean_inc_ref(v_fst_1084_);
lean_dec(v___y_1082_);
v_val_1088_ = lean_ctor_get(v_fst_1084_, 0);
lean_inc(v_val_1088_);
lean_dec_ref_known(v_fst_1084_, 1);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v_val_1088_, v_tag_1089_};
return _res;
}
else
{
lean_object* v_snd_1085_; lean_object* v___x_1086_; uint8_t v_tag_1087_; 
v_snd_1085_ = lean_ctor_get(v___y_1082_, 1);
lean_inc(v_snd_1085_);
lean_dec(v___y_1082_);
v___x_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1086_, 0, v_snd_1085_);
v_tag_1087_ = 0;
struct lean_results_1 _res = {v___x_1086_, v_tag_1087_};
return _res;
}
}
else
{
uint8_t v_tag_1090_; 
v_tag_1090_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1090_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1(lean_object* v_init_1091_, lean_object* v_forbidden_1092_, uint8_t v_ignoreLetDecls_1093_, lean_object* v_as_1094_, size_t v_sz_1095_, size_t v_i_1096_, lean_object* v_b_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_usize_dec_lt(v_i_1096_, v_sz_1095_);
if (v___x_1103_ == 0)
{
uint8_t v_tag_1104_; 
v_tag_1104_ = 0;
struct lean_results_1 _res = {v_b_1097_, v_tag_1104_};
return _res;
}
else
{
lean_object* v_snd_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1127_; 
v_snd_1105_ = lean_ctor_get(v_b_1097_, 1);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_b_1097_);
if (v_isSharedCheck_1127_ == 0)
{
lean_object* v_unused_1128_; 
v_unused_1128_ = lean_ctor_get(v_b_1097_, 0);
lean_dec(v_unused_1128_);
v___x_1107_ = v_b_1097_;
v_isShared_1108_ = v_isSharedCheck_1127_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_snd_1105_);
lean_dec(v_b_1097_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1127_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1109_; lean_object* v_a_1110_; lean_object* v___y_1111_; uint8_t v___y_1112_; 
v___x_1109_ = lean_box(0);
v_a_1110_ = lean_array_uget_borrowed(v_as_1094_, v_i_1096_);
lean_inc(v_snd_1105_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0(v_init_1091_, v_forbidden_1092_, v_ignoreLetDecls_1093_, v_a_1110_, v_snd_1105_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
if (v___y_1112_ == 0)
{
if (lean_obj_tag(v___y_1111_) == 0)
{
lean_object* v___x_1113_; lean_object* v___x_1115_; 
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v___y_1111_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 0, v___x_1113_);
v___x_1115_ = v___x_1107_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v_snd_1105_);
v___x_1115_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
uint8_t v_tag_1116_; 
v_tag_1116_ = 0;
struct lean_results_1 _res = {v___x_1115_, v_tag_1116_};
return _res;
}
}
else
{
lean_object* v_a_1118_; lean_object* v___x_1120_; 
lean_dec(v_snd_1105_);
v_a_1118_ = lean_ctor_get(v___y_1111_, 0);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___y_1111_, 1);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 1, v_a_1118_);
lean_ctor_set(v___x_1107_, 0, v___x_1109_);
v___x_1120_ = v___x_1107_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1109_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_a_1118_);
v___x_1120_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
size_t v___x_1121_; size_t v___x_1122_; 
v___x_1121_ = ((size_t)1ULL);
v___x_1122_ = lean_usize_add(v_i_1096_, v___x_1121_);
v_i_1096_ = v___x_1122_;
v_b_1097_ = v___x_1120_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1126_; 
lean_del_object(v___x_1107_);
lean_dec(v_snd_1105_);
v_tag_1126_ = 1;
struct lean_results_1 _res = {v___y_1111_, v_tag_1126_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1___boxed(lean_object* v_init_1129_, lean_object* v_forbidden_1130_, lean_object* v_ignoreLetDecls_1131_, lean_object* v_as_1132_, lean_object* v_sz_1133_, lean_object* v_i_1134_, lean_object* v_b_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1141_; size_t v_sz_boxed_1142_; size_t v_i_boxed_1143_; lean_object* v_res_1144_; 
v_ignoreLetDecls_boxed_1141_ = lean_unbox(v_ignoreLetDecls_1131_);
v_sz_boxed_1142_ = lean_unbox_usize(v_sz_1133_);
lean_dec(v_sz_1133_);
v_i_boxed_1143_ = lean_unbox_usize(v_i_1134_);
lean_dec(v_i_1134_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__1(v_init_1129_, v_forbidden_1130_, v_ignoreLetDecls_boxed_1141_, v_as_1132_, v_sz_boxed_1142_, v_i_boxed_1143_, v_b_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v_res_1144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1144_, 0, _res.v0);
}
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec_ref(v_as_1132_);
lean_dec(v_forbidden_1130_);
lean_dec_ref(v_init_1129_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0___boxed(lean_object* v_init_1145_, lean_object* v_forbidden_1146_, lean_object* v_ignoreLetDecls_1147_, lean_object* v_n_1148_, lean_object* v_b_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1155_; lean_object* v_res_1156_; 
v_ignoreLetDecls_boxed_1155_ = lean_unbox(v_ignoreLetDecls_1147_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0(v_init_1145_, v_forbidden_1146_, v_ignoreLetDecls_boxed_1155_, v_n_1148_, v_b_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v_res_1156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1156_, 0, _res.v0);
}
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec_ref(v_n_1148_);
lean_dec(v_forbidden_1146_);
lean_dec_ref(v_init_1145_);
return v_res_1156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0(lean_object* v_forbidden_1157_, uint8_t v_ignoreLetDecls_1158_, lean_object* v_t_1159_, lean_object* v_init_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_root_1166_; lean_object* v_tail_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v_root_1166_ = lean_ctor_get(v_t_1159_, 0);
v_tail_1167_ = lean_ctor_get(v_t_1159_, 1);
lean_inc_ref(v_init_1160_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0(v_init_1160_, v_forbidden_1157_, v_ignoreLetDecls_1158_, v_root_1166_, v_init_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
lean_dec_ref(v_init_1160_);
if (v___y_1169_ == 0)
{
if (lean_obj_tag(v___y_1168_) == 0)
{
lean_object* v_a_1170_; uint8_t v_tag_1171_; 
v_a_1170_ = lean_ctor_get(v___y_1168_, 0);
lean_inc(v_a_1170_);
lean_dec_ref_known(v___y_1168_, 1);
v_tag_1171_ = 0;
struct lean_results_1 _res = {v_a_1170_, v_tag_1171_};
return _res;
}
else
{
lean_object* v_a_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; size_t v_sz_1175_; size_t v___x_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
v_a_1172_ = lean_ctor_get(v___y_1168_, 0);
lean_inc(v_a_1172_);
lean_dec_ref_known(v___y_1168_, 1);
v___x_1173_ = lean_box(0);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
lean_ctor_set(v___x_1174_, 1, v_a_1172_);
v_sz_1175_ = lean_array_size(v_tail_1167_);
v___x_1176_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1(v_forbidden_1157_, v_ignoreLetDecls_1158_, v_tail_1167_, v_sz_1175_, v___x_1176_, v___x_1174_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
lean_object* v_fst_1179_; 
v_fst_1179_ = lean_ctor_get(v___y_1177_, 0);
if (!lean_is_scalar(v_fst_1179_))
{
lean_object* v_val_1182_; uint8_t v_tag_1183_; 
lean_inc_ref(v_fst_1179_);
lean_dec(v___y_1177_);
v_val_1182_ = lean_ctor_get(v_fst_1179_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v_fst_1179_, 1);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v_val_1182_, v_tag_1183_};
return _res;
}
else
{
lean_object* v_snd_1180_; uint8_t v_tag_1181_; 
v_snd_1180_ = lean_ctor_get(v___y_1177_, 1);
lean_inc(v_snd_1180_);
lean_dec(v___y_1177_);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v_snd_1180_, v_tag_1181_};
return _res;
}
}
else
{
uint8_t v_tag_1184_; 
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1177_, v_tag_1184_};
return _res;
}
}
}
else
{
uint8_t v_tag_1185_; 
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1168_, v_tag_1185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0___boxed(lean_object* v_forbidden_1186_, lean_object* v_ignoreLetDecls_1187_, lean_object* v_t_1188_, lean_object* v_init_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1195_; lean_object* v_res_1196_; 
v_ignoreLetDecls_boxed_1195_ = lean_unbox(v_ignoreLetDecls_1187_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0(v_forbidden_1186_, v_ignoreLetDecls_boxed_1195_, v_t_1188_, v_init_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec_ref(v_t_1188_);
lean_dec(v_forbidden_1186_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1(lean_object* v_as_1197_, size_t v_i_1198_, size_t v_stop_1199_, lean_object* v_b_1200_){
_start:
{
lean_object* v___y_1202_; uint8_t v___x_1206_; 
v___x_1206_ = lean_usize_dec_eq(v_i_1198_, v_stop_1199_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = lean_array_uget_borrowed(v_as_1197_, v_i_1198_);
v___x_1208_ = l_Lean_Expr_isFVar(v___x_1207_);
if (v___x_1208_ == 0)
{
v___y_1202_ = v_b_1200_;
goto v___jp_1201_;
}
else
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = l_Lean_Expr_fvarId_x21(v___x_1207_);
v___x_1210_ = l_Lean_FVarIdSet_insert(v_b_1200_, v___x_1209_);
v___y_1202_ = v___x_1210_;
goto v___jp_1201_;
}
}
else
{
return v_b_1200_;
}
v___jp_1201_:
{
size_t v___x_1203_; size_t v___x_1204_; 
v___x_1203_ = ((size_t)1ULL);
v___x_1204_ = lean_usize_add(v_i_1198_, v___x_1203_);
v_i_1198_ = v___x_1204_;
v_b_1200_ = v___y_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1___boxed(lean_object* v_as_1211_, lean_object* v_i_1212_, lean_object* v_stop_1213_, lean_object* v_b_1214_){
_start:
{
size_t v_i_boxed_1215_; size_t v_stop_boxed_1216_; lean_object* v_res_1217_; 
v_i_boxed_1215_ = lean_unbox_usize(v_i_1212_);
lean_dec(v_i_1212_);
v_stop_boxed_1216_ = lean_unbox_usize(v_stop_1213_);
lean_dec(v_stop_1213_);
v_res_1217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1(v_as_1211_, v_i_boxed_1215_, v_stop_boxed_1216_, v_b_1214_);
lean_dec_ref(v_as_1211_);
return v_res_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFVarSetToGeneralize(lean_object* v_targets_1218_, lean_object* v_forbidden_1219_, uint8_t v_ignoreLetDecls_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v_r_1226_; lean_object* v___y_1228_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v_r_1226_ = lean_box(1);
v___x_1237_ = lean_unsigned_to_nat(0u);
v___x_1238_ = lean_array_get_size(v_targets_1218_);
v___x_1239_ = lean_nat_dec_lt(v___x_1237_, v___x_1238_);
if (v___x_1239_ == 0)
{
v___y_1228_ = v_r_1226_;
goto v___jp_1227_;
}
else
{
size_t v___x_1240_; size_t v___x_1241_; lean_object* v___x_1242_; 
v___x_1240_ = ((size_t)0ULL);
v___x_1241_ = lean_usize_of_nat(v___x_1238_);
v___x_1242_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getFVarSetToGeneralize_spec__1(v_targets_1218_, v___x_1240_, v___x_1241_, v_r_1226_);
v___y_1228_ = v___x_1242_;
goto v___jp_1227_;
}
v___jp_1227_:
{
lean_object* v_lctx_1229_; lean_object* v_decls_1230_; lean_object* v___x_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; 
v_lctx_1229_ = lean_ctor_get(v_a_1221_, 2);
v_decls_1230_ = lean_ctor_get(v_lctx_1229_, 1);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___y_1228_);
lean_ctor_set(v___x_1231_, 1, v_r_1226_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0(v_forbidden_1219_, v_ignoreLetDecls_1220_, v_decls_1230_, v___x_1231_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
if (v___y_1233_ == 0)
{
lean_object* v_snd_1234_; uint8_t v_tag_1235_; 
v_snd_1234_ = lean_ctor_get(v___y_1232_, 1);
lean_inc(v_snd_1234_);
lean_dec(v___y_1232_);
v_tag_1235_ = 0;
struct lean_results_1 _res = {v_snd_1234_, v_tag_1235_};
return _res;
}
else
{
uint8_t v_tag_1236_; 
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1232_, v_tag_1236_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFVarSetToGeneralize___boxed(lean_object* v_targets_1243_, lean_object* v_forbidden_1244_, lean_object* v_ignoreLetDecls_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1251_; lean_object* v_res_1252_; 
v_ignoreLetDecls_boxed_1251_ = lean_unbox(v_ignoreLetDecls_1245_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarSetToGeneralize(v_targets_1243_, v_forbidden_1244_, v_ignoreLetDecls_boxed_1251_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v_res_1252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1252_, 0, _res.v0);
}
lean_dec(v_a_1249_);
lean_dec_ref(v_a_1248_);
lean_dec(v_a_1247_);
lean_dec_ref(v_a_1246_);
lean_dec(v_forbidden_1244_);
lean_dec_ref(v_targets_1243_);
return v_res_1252_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4(lean_object* v_forbidden_1253_, uint8_t v_ignoreLetDecls_1254_, lean_object* v_as_1255_, size_t v_sz_1256_, size_t v_i_1257_, lean_object* v_b_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___redArg(v_forbidden_1253_, v_ignoreLetDecls_1254_, v_as_1255_, v_sz_1256_, v_i_1257_, v_b_1258_, v___y_1260_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4___boxed(lean_object* v_forbidden_1266_, lean_object* v_ignoreLetDecls_1267_, lean_object* v_as_1268_, lean_object* v_sz_1269_, lean_object* v_i_1270_, lean_object* v_b_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1277_; size_t v_sz_boxed_1278_; size_t v_i_boxed_1279_; lean_object* v_res_1280_; 
v_ignoreLetDecls_boxed_1277_ = lean_unbox(v_ignoreLetDecls_1267_);
v_sz_boxed_1278_ = lean_unbox_usize(v_sz_1269_);
lean_dec(v_sz_1269_);
v_i_boxed_1279_ = lean_unbox_usize(v_i_1270_);
lean_dec(v_i_1270_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__1_spec__4(v_forbidden_1266_, v_ignoreLetDecls_boxed_1277_, v_as_1268_, v_sz_boxed_1278_, v_i_boxed_1279_, v_b_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec_ref(v_as_1268_);
lean_dec(v_forbidden_1266_);
return v_res_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4(lean_object* v_forbidden_1281_, uint8_t v_ignoreLetDecls_1282_, lean_object* v_as_1283_, size_t v_sz_1284_, size_t v_i_1285_, lean_object* v_b_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___redArg(v_forbidden_1281_, v_ignoreLetDecls_1282_, v_as_1283_, v_sz_1284_, v_i_1285_, v_b_1286_, v___y_1288_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_forbidden_1294_, lean_object* v_ignoreLetDecls_1295_, lean_object* v_as_1296_, lean_object* v_sz_1297_, lean_object* v_i_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1305_; size_t v_sz_boxed_1306_; size_t v_i_boxed_1307_; lean_object* v_res_1308_; 
v_ignoreLetDecls_boxed_1305_ = lean_unbox(v_ignoreLetDecls_1295_);
v_sz_boxed_1306_ = lean_unbox_usize(v_sz_1297_);
lean_dec(v_sz_1297_);
v_i_boxed_1307_ = lean_unbox_usize(v_i_1298_);
lean_dec(v_i_1298_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getFVarSetToGeneralize_spec__0_spec__0_spec__2_spec__4(v_forbidden_1294_, v_ignoreLetDecls_boxed_1305_, v_as_1296_, v_sz_boxed_1306_, v_i_boxed_1307_, v_b_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v_res_1308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1308_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec_ref(v_as_1296_);
lean_dec(v_forbidden_1294_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0_spec__0(lean_object* v_init_1309_, lean_object* v_x_1310_){
_start:
{
if (!lean_is_scalar(v_x_1310_))
{
lean_object* v_k_1311_; lean_object* v_l_1312_; lean_object* v_r_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v_k_1311_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_k_1311_);
v_l_1312_ = lean_ctor_get(v_x_1310_, 3);
lean_inc(v_l_1312_);
v_r_1313_ = lean_ctor_get(v_x_1310_, 4);
lean_inc(v_r_1313_);
lean_dec_ref_known(v_x_1310_, 5);
v___x_1314_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0_spec__0(v_init_1309_, v_l_1312_);
v___x_1315_ = lean_array_push(v___x_1314_, v_k_1311_);
v_init_1309_ = v___x_1315_;
v_x_1310_ = v_r_1313_;
goto _start;
}
else
{
return v_init_1309_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFVarsToGeneralize(lean_object* v_targets_1317_, lean_object* v_forbidden_1318_, uint8_t v_ignoreLetDecls_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_){
_start:
{
lean_object* v___y_1325_; uint8_t v___y_1326_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkGeneralizationForbiddenSet(v_targets_1317_, v_forbidden_1318_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_);
v___y_1325_ = _res.v0;
v___y_1326_ = _res.v1;
}
if (v___y_1326_ == 0)
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarSetToGeneralize(v_targets_1317_, v___y_1325_, v_ignoreLetDecls_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
lean_dec(v___y_1325_);
if (v___y_1328_ == 0)
{
lean_object* v___y_1330_; 
if (!lean_is_scalar(v___y_1327_))
{
lean_object* v_size_1335_; 
v_size_1335_ = lean_ctor_get(v___y_1327_, 0);
lean_inc(v_size_1335_);
v___y_1330_ = v_size_1335_;
goto v___jp_1329_;
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_unsigned_to_nat(0u);
v___y_1330_ = v___x_1336_;
goto v___jp_1329_;
}
v___jp_1329_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_mk_empty_array_with_capacity(v___y_1330_);
lean_dec(v___y_1330_);
v___x_1332_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0_spec__0(v___x_1331_, v___y_1327_);
return l_Lean_Meta_sortFVarIds___redArg(v___x_1332_, v_a_1320_);
}
}
else
{
uint8_t v_tag_1337_; 
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1327_, v_tag_1337_};
return _res;
}
}
else
{
uint8_t v_tag_1338_; 
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___y_1325_, v_tag_1338_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFVarsToGeneralize___boxed(lean_object* v_targets_1339_, lean_object* v_forbidden_1340_, lean_object* v_ignoreLetDecls_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_){
_start:
{
uint8_t v_ignoreLetDecls_boxed_1347_; lean_object* v_res_1348_; 
v_ignoreLetDecls_boxed_1347_ = lean_unbox(v_ignoreLetDecls_1341_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarsToGeneralize(v_targets_1339_, v_forbidden_1340_, v_ignoreLetDecls_boxed_1347_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_);
v_res_1348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1348_, 0, _res.v0);
}
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec_ref(v_targets_1339_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0(lean_object* v_init_1349_, lean_object* v_t_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Meta_getFVarsToGeneralize_spec__0_spec__0(v_init_1349_, v_t_1350_);
return v___x_1351_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_GeneralizeVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_GeneralizeVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_GeneralizeVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_GeneralizeVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_GeneralizeVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_GeneralizeVars(builtin);
}
#ifdef __cplusplus
}
#endif
