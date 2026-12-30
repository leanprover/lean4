// Lean compiler output
// Module: Lean.Meta.CollectFVars
// Imports: public import Lean.Util.CollectFVars public import Lean.Meta.Basic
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
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_erase(lean_object*, lean_object*);
lean_object* l_Lean_LocalInstances_erase(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_sortFVarIds___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_collectFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalDecl_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_collectFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_CollectFVars_State_addDependencies(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_addDependencies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_removeUnused___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_removeUnused___closed__0 = (const lean_object*)&l_Lean_Meta_removeUnused___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_removeUnused(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_removeUnused___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_mkFreshRevertedMVarAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkFreshRevertedMVarAt___closed__0 = (const lean_object*)&l_Lean_Meta_mkFreshRevertedMVarAt___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkFreshRevertedMVarAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkFreshRevertedMVarAt___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshRevertedMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshRevertedMVarAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg(v_e_30_, v___y_33_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___boxed(lean_object* v_e_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0(v_e_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_collectFVars(lean_object* v_e_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___y_54_; uint8_t v___y_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; uint8_t v_tag_60_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Expr_collectFVars_spec__0___redArg(v_e_47_, v_a_50_);
v___y_54_ = _res.v0;
v___y_55_ = _res.v1;
}
v___x_56_ = lean_st_ref_take(v_a_48_);
v___x_57_ = lean_box(0);
v___x_58_ = l_Lean_collectFVars(v___x_56_, v___y_54_);
v___x_59_ = lean_st_ref_put(v_a_48_, v___x_58_);
v_tag_60_ = 0;
struct lean_results_1 _res = {v___x_57_, v_tag_60_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_collectFVars___boxed(lean_object* v_e_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_e_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalDecl_collectFVars(lean_object* v_localDecl_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
if (lean_ptr_tag(v_localDecl_69_) == 0)
{
lean_object* v_type_76_; 
v_type_76_ = lean_ctor_get(v_localDecl_69_, 3);
lean_inc_ref(v_type_76_);
lean_dec_ref_known(v_localDecl_69_, 4);
return l_Lean_Expr_collectFVars(v_type_76_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
}
else
{
lean_object* v_type_79_; lean_object* v_value_80_; lean_object* v___y_81_; uint8_t v___y_82_; 
v_type_79_ = lean_ctor_get(v_localDecl_69_, 3);
lean_inc_ref(v_type_79_);
v_value_80_ = lean_ctor_get(v_localDecl_69_, 4);
lean_inc_ref(v_value_80_);
lean_dec_ref_known(v_localDecl_69_, 5);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_type_79_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
lean_dec(v___y_81_);
return l_Lean_Expr_collectFVars(v_value_80_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
}
else
{
lean_dec_ref(v_value_80_);
struct lean_results_1 _res = {v___y_81_, v___y_82_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_collectFVars___boxed(lean_object* v_localDecl_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_LocalDecl_collectFVars(v_localDecl_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg(lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v_fvarIds_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_96_ = lean_st_ref_get(v_a_94_);
v___x_97_ = lean_st_ref_get(v_a_93_);
v_fvarIds_98_ = lean_ctor_get(v___x_96_, 2);
lean_inc_ref(v_fvarIds_98_);
lean_dec(v___x_96_);
v___x_99_ = lean_array_get_size(v_fvarIds_98_);
v___x_100_ = lean_nat_dec_lt(v___x_97_, v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; uint8_t v_tag_102_; 
lean_dec_ref(v_fvarIds_98_);
lean_dec(v___x_97_);
v___x_101_ = lean_box(0);
v_tag_102_ = 0;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
else
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; uint8_t v_tag_109_; 
v___x_103_ = lean_array_fget(v_fvarIds_98_, v___x_97_);
lean_dec(v___x_97_);
lean_dec_ref(v_fvarIds_98_);
v___x_104_ = lean_st_ref_take(v_a_93_);
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_add(v___x_104_, v___x_105_);
lean_dec(v___x_104_);
v___x_107_ = lean_st_ref_put(v_a_93_, v___x_106_);
v___x_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_103_);
v_tag_109_ = 0;
struct lean_results_1 _res = {v___x_108_, v_tag_109_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg___boxed(lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg(v_a_110_, v_a_111_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v_a_111_);
lean_dec(v_a_110_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f(lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
return l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg(v_a_114_, v_a_115_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___boxed(lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f(v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec(v_a_123_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go(lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v___y_138_; uint8_t v___y_139_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_getNext_x3f___redArg(v_a_131_, v_a_132_);
v___y_138_ = _res.v0;
v___y_139_ = _res.v1;
}
if (v___y_139_ == 0)
{
if (lean_obj_tag(v___y_138_) == 1)
{
lean_object* v_val_140_; lean_object* v_lctx_141_; lean_object* v___x_142_; 
v_val_140_ = lean_ctor_get(v___y_138_, 0);
lean_inc(v_val_140_);
lean_dec_ref_known(v___y_138_, 1);
v_lctx_141_ = lean_ctor_get(v_a_133_, 2);
v___x_142_ = lean_local_ctx_find(v_lctx_141_, v_val_140_);
lean_dec(v_val_140_);
if (lean_obj_tag(v___x_142_) == 1)
{
lean_object* v_val_143_; lean_object* v___y_144_; uint8_t v___y_145_; 
v_val_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc(v_val_143_);
lean_dec_ref_known(v___x_142_, 1);
{
struct lean_results_1 _res = l_Lean_LocalDecl_collectFVars(v_val_143_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
if (v___y_145_ == 0)
{
lean_dec(v___y_144_);
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_144_, v___y_145_};
return _res;
}
}
else
{
lean_object* v___x_148_; uint8_t v_tag_149_; 
lean_dec(v___x_142_);
v___x_148_ = lean_box(0);
v_tag_149_ = 0;
struct lean_results_1 _res = {v___x_148_, v_tag_149_};
return _res;
}
}
else
{
lean_object* v___x_150_; uint8_t v_tag_151_; 
lean_dec(v___y_138_);
v___x_150_ = lean_box(0);
v_tag_151_ = 0;
struct lean_results_1 _res = {v___x_150_, v_tag_151_};
return _res;
}
}
else
{
uint8_t v_tag_152_; 
v_tag_152_ = 1;
struct lean_results_1 _res = {v___y_138_, v_tag_152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go___boxed(lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go(v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec(v_a_153_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_CollectFVars_State_addDependencies(lean_object* v_s_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___y_170_; uint8_t v___y_171_; 
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = lean_st_mk_ref(v_s_161_);
v___x_169_ = lean_st_mk_ref(v___x_167_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectFVars_0__Lean_CollectFVars_State_addDependencies_go(v___x_169_, v___x_168_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v_tag_174_; 
lean_dec(v___y_170_);
v___x_172_ = lean_st_ref_get(v___x_169_);
lean_dec(v___x_169_);
lean_dec(v___x_172_);
v___x_173_ = lean_st_ref_get(v___x_168_);
lean_dec(v___x_168_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
else
{
uint8_t v_tag_175_; 
lean_dec(v___x_169_);
lean_dec(v___x_168_);
v_tag_175_ = 1;
struct lean_results_1 _res = {v___y_170_, v_tag_175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_addDependencies___boxed(lean_object* v_s_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l_Lean_CollectFVars_State_addDependencies(v_s_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v_a_180_);
lean_dec_ref(v_a_179_);
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
return v_res_182_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg(lean_object* v_k_183_, lean_object* v_t_184_){
_start:
{
if (!lean_is_scalar(v_t_184_))
{
lean_object* v_k_185_; lean_object* v_l_186_; lean_object* v_r_187_; uint8_t v___x_188_; 
v_k_185_ = lean_ctor_get(v_t_184_, 1);
v_l_186_ = lean_ctor_get(v_t_184_, 3);
v_r_187_ = lean_ctor_get(v_t_184_, 4);
v___x_188_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_183_, v_k_185_);
switch(v___x_188_)
{
case 0:
{
v_t_184_ = v_l_186_;
goto _start;
}
case 1:
{
uint8_t v___x_190_; 
v___x_190_ = 1;
return v___x_190_;
}
case 2:
{
v_t_184_ = v_r_187_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_192_; 
v___x_192_ = 0;
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg___boxed(lean_object* v_k_193_, lean_object* v_t_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg(v_k_193_, v_t_194_);
lean_dec(v_t_194_);
lean_dec(v_k_193_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1(lean_object* v_as_197_, size_t v_i_198_, size_t v_stop_199_, lean_object* v_b_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
uint8_t v___x_206_; 
v___x_206_ = lean_usize_dec_eq(v_i_198_, v_stop_199_);
if (v___x_206_ == 0)
{
lean_object* v_snd_207_; lean_object* v_snd_208_; lean_object* v_snd_209_; lean_object* v_fst_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_264_; 
v_snd_207_ = lean_ctor_get(v_b_200_, 1);
lean_inc(v_snd_207_);
v_snd_208_ = lean_ctor_get(v_snd_207_, 1);
lean_inc(v_snd_208_);
v_snd_209_ = lean_ctor_get(v_snd_208_, 1);
v_fst_210_ = lean_ctor_get(v_b_200_, 0);
v_isSharedCheck_264_ = !lean_is_exclusive(v_b_200_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; 
v_unused_265_ = lean_ctor_get(v_b_200_, 1);
lean_dec(v_unused_265_);
v___x_212_ = v_b_200_;
v_isShared_213_ = v_isSharedCheck_264_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_fst_210_);
lean_dec(v_b_200_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_264_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v_fst_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_262_; 
v_fst_214_ = lean_ctor_get(v_snd_207_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v_snd_207_);
if (v_isSharedCheck_262_ == 0)
{
lean_object* v_unused_263_; 
v_unused_263_ = lean_ctor_get(v_snd_207_, 1);
lean_dec(v_unused_263_);
v___x_216_ = v_snd_207_;
v_isShared_217_ = v_isSharedCheck_262_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_fst_214_);
lean_dec(v_snd_207_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_262_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_fst_218_; lean_object* v_fvarSet_219_; size_t v___x_220_; size_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_fst_218_ = lean_ctor_get(v_snd_208_, 0);
v_fvarSet_219_ = lean_ctor_get(v_snd_209_, 1);
v___x_220_ = ((size_t)1ULL);
v___x_221_ = lean_usize_sub(v_i_198_, v___x_220_);
v___x_222_ = lean_array_uget_borrowed(v_as_197_, v___x_221_);
v___x_223_ = l_Lean_Expr_fvarId_x21(v___x_222_);
v___x_224_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg(v___x_223_, v_fvarSet_219_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_225_ = l_Lean_LocalContext_erase(v_fst_210_, v___x_223_);
v___x_226_ = l_Lean_LocalInstances_erase(v_fst_214_, v___x_223_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_226_);
v___x_228_ = v___x_216_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_snd_208_);
v___x_228_ = v_reuseFailAlloc_234_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_230_; 
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 1, v___x_228_);
lean_ctor_set(v___x_212_, 0, v___x_225_);
v___x_230_ = v___x_212_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___x_228_);
v___x_230_ = v_reuseFailAlloc_233_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
v_i_198_ = v___x_221_;
v_b_200_ = v___x_230_;
goto _start;
}
}
}
else
{
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_259_; 
lean_inc(v_fst_218_);
lean_inc(v_snd_209_);
lean_dec(v___x_223_);
v_isSharedCheck_259_ = !lean_is_exclusive(v_snd_208_);
if (v_isSharedCheck_259_ == 0)
{
lean_object* v_unused_260_; lean_object* v_unused_261_; 
v_unused_260_ = lean_ctor_get(v_snd_208_, 1);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_snd_208_, 0);
lean_dec(v_unused_261_);
v___x_236_ = v_snd_208_;
v_isShared_237_ = v_isSharedCheck_259_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_snd_208_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_259_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; 
lean_inc(v___x_222_);
v___x_238_ = lean_infer_type(v___x_222_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
if (lean_ptr_tag(v___x_238_) == 0)
{
lean_object* v_a_239_; lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_239_);
lean_dec_ref_known(v___x_238_, 1);
v___x_240_ = lean_st_mk_ref(v_snd_209_);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_a_239_, v___x_240_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_246_; 
lean_dec(v___y_241_);
v___x_243_ = lean_st_ref_get(v___x_240_);
lean_dec(v___x_240_);
lean_inc(v___x_222_);
v___x_244_ = lean_array_push(v_fst_218_, v___x_222_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v___x_243_);
lean_ctor_set(v___x_236_, 0, v___x_244_);
v___x_246_ = v___x_236_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_243_);
v___x_246_ = v_reuseFailAlloc_255_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_248_; 
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v___x_246_);
v___x_248_ = v___x_216_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_fst_214_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_246_);
v___x_248_ = v_reuseFailAlloc_254_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_250_; 
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 1, v___x_248_);
v___x_250_ = v___x_212_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_fst_210_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v___x_248_);
v___x_250_ = v_reuseFailAlloc_253_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
v_i_198_ = v___x_221_;
v_b_200_ = v___x_250_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_256_; 
lean_dec(v___x_240_);
lean_del_object(v___x_236_);
lean_dec(v_fst_218_);
lean_del_object(v___x_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_212_);
lean_dec(v_fst_210_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_256_};
return _res;
}
}
else
{
lean_object* v_a_257_; uint8_t v_tag_258_; 
lean_del_object(v___x_236_);
lean_dec(v_fst_218_);
lean_del_object(v___x_216_);
lean_dec(v_fst_214_);
lean_del_object(v___x_212_);
lean_dec(v_fst_210_);
lean_dec(v_snd_209_);
v_a_257_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_257_);
lean_dec_ref_known(v___x_238_, 1);
v_tag_258_ = 1;
struct lean_results_1 _res = {v_a_257_, v_tag_258_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_266_; 
v_tag_266_ = 0;
struct lean_results_1 _res = {v_b_200_, v_tag_266_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1___boxed(lean_object* v_as_267_, lean_object* v_i_268_, lean_object* v_stop_269_, lean_object* v_b_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
size_t v_i_boxed_276_; size_t v_stop_boxed_277_; lean_object* v_res_278_; 
v_i_boxed_276_ = lean_unbox_usize(v_i_268_);
lean_dec(v_i_268_);
v_stop_boxed_277_ = lean_unbox_usize(v_stop_269_);
lean_dec(v_stop_269_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1(v_as_267_, v_i_boxed_276_, v_stop_boxed_277_, v_b_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec_ref(v_as_267_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_removeUnused(lean_object* v_vars_281_, lean_object* v_used_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_fst_289_; lean_object* v_fst_290_; lean_object* v_fst_291_; lean_object* v_lctx_296_; lean_object* v_localInstances_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v_lctx_296_ = lean_ctor_get(v_a_283_, 2);
v_localInstances_297_ = lean_ctor_get(v_a_283_, 3);
v___x_298_ = lean_unsigned_to_nat(0u);
v___x_299_ = ((lean_object*)(l_Lean_Meta_removeUnused___closed__0));
v___x_300_ = lean_array_get_size(v_vars_281_);
v___x_301_ = lean_nat_dec_lt(v___x_298_, v___x_300_);
if (v___x_301_ == 0)
{
lean_dec_ref(v_used_282_);
lean_inc_ref(v_localInstances_297_);
lean_inc_ref(v_lctx_296_);
v_fst_289_ = v_lctx_296_;
v_fst_290_ = v_localInstances_297_;
v_fst_291_ = v___x_299_;
goto v___jp_288_;
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; size_t v___x_305_; size_t v___x_306_; lean_object* v___y_307_; uint8_t v___y_308_; 
v___x_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_299_);
lean_ctor_set(v___x_302_, 1, v_used_282_);
lean_inc_ref(v_localInstances_297_);
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v_localInstances_297_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
lean_inc_ref(v_lctx_296_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v_lctx_296_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = lean_usize_of_nat(v___x_300_);
v___x_306_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Meta_removeUnused_spec__1(v_vars_281_, v___x_305_, v___x_306_, v___x_304_, v_a_283_, v_a_284_, v_a_285_, v_a_286_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
if (v___y_308_ == 0)
{
lean_object* v_snd_309_; lean_object* v_snd_310_; lean_object* v_fst_311_; lean_object* v_fst_312_; lean_object* v_fst_313_; 
v_snd_309_ = lean_ctor_get(v___y_307_, 1);
lean_inc(v_snd_309_);
v_snd_310_ = lean_ctor_get(v_snd_309_, 1);
lean_inc(v_snd_310_);
v_fst_311_ = lean_ctor_get(v___y_307_, 0);
lean_inc(v_fst_311_);
lean_dec(v___y_307_);
v_fst_312_ = lean_ctor_get(v_snd_309_, 0);
lean_inc(v_fst_312_);
lean_dec(v_snd_309_);
v_fst_313_ = lean_ctor_get(v_snd_310_, 0);
lean_inc(v_fst_313_);
lean_dec(v_snd_310_);
v_fst_289_ = v_fst_311_;
v_fst_290_ = v_fst_312_;
v_fst_291_ = v_fst_313_;
goto v___jp_288_;
}
else
{
uint8_t v_tag_314_; 
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_307_, v_tag_314_};
return _res;
}
}
v___jp_288_:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v_tag_295_; 
v___x_292_ = l_Array_reverse___redArg(v_fst_291_);
v___x_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_293_, 0, v_fst_290_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v_fst_289_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_removeUnused___boxed(lean_object* v_vars_315_, lean_object* v_used_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
{
struct lean_results_1 _res = l_Lean_Meta_removeUnused(v_vars_315_, v_used_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_);
v_res_322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_322_, 0, _res.v0);
}
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec_ref(v_vars_315_);
return v_res_322_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0(lean_object* v_00_u03b2_323_, lean_object* v_k_324_, lean_object* v_t_325_){
_start:
{
uint8_t v___x_326_; 
v___x_326_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___redArg(v_k_324_, v_t_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0___boxed(lean_object* v_00_u03b2_327_, lean_object* v_k_328_, lean_object* v_t_329_){
_start:
{
uint8_t v_res_330_; lean_object* v_r_331_; 
v_res_330_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_removeUnused_spec__0(v_00_u03b2_327_, v_k_328_, v_t_329_);
lean_dec(v_t_329_);
lean_dec(v_k_328_);
v_r_331_ = lean_box(v_res_330_);
return v_r_331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg(lean_object* v_e_332_, lean_object* v___y_333_){
_start:
{
uint8_t v___x_335_; 
v___x_335_ = l_Lean_Expr_hasMVar(v_e_332_);
if (v___x_335_ == 0)
{
uint8_t v_tag_336_; 
v_tag_336_ = 0;
struct lean_results_1 _res = {v_e_332_, v_tag_336_};
return _res;
}
else
{
lean_object* v___x_337_; lean_object* v_mctx_338_; lean_object* v___x_339_; lean_object* v_fst_340_; lean_object* v_snd_341_; lean_object* v___x_342_; lean_object* v_cache_343_; lean_object* v_zetaDeltaFVarIds_344_; lean_object* v_postponed_345_; lean_object* v_diag_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_355_; 
v___x_337_ = lean_st_ref_get(v___y_333_);
v_mctx_338_ = lean_ctor_get(v___x_337_, 0);
lean_inc_ref(v_mctx_338_);
lean_dec(v___x_337_);
v___x_339_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_332_, v_mctx_338_);
v_fst_340_ = lean_ctor_get(v___x_339_, 0);
lean_inc(v_fst_340_);
v_snd_341_ = lean_ctor_get(v___x_339_, 1);
lean_inc(v_snd_341_);
lean_dec_ref(v___x_339_);
v___x_342_ = lean_st_ref_take(v___y_333_);
v_cache_343_ = lean_ctor_get(v___x_342_, 1);
v_zetaDeltaFVarIds_344_ = lean_ctor_get(v___x_342_, 2);
v_postponed_345_ = lean_ctor_get(v___x_342_, 3);
v_diag_346_ = lean_ctor_get(v___x_342_, 4);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_342_);
if (v_isSharedCheck_355_ == 0)
{
lean_object* v_unused_356_; 
v_unused_356_ = lean_ctor_get(v___x_342_, 0);
lean_dec(v_unused_356_);
v___x_348_ = v___x_342_;
v_isShared_349_ = v_isSharedCheck_355_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_diag_346_);
lean_inc(v_postponed_345_);
lean_inc(v_zetaDeltaFVarIds_344_);
lean_inc(v_cache_343_);
lean_dec(v___x_342_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_355_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v_snd_341_);
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_snd_341_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_cache_343_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_zetaDeltaFVarIds_344_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v_postponed_345_);
lean_ctor_set(v_reuseFailAlloc_354_, 4, v_diag_346_);
v___x_351_ = v_reuseFailAlloc_354_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; uint8_t v_tag_353_; 
v___x_352_ = lean_st_ref_put(v___y_333_, v___x_351_);
v_tag_353_ = 0;
struct lean_results_1 _res = {v_fst_340_, v_tag_353_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg___boxed(lean_object* v_e_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg(v_e_357_, v___y_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v___y_358_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0(lean_object* v_e_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg(v_e_361_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___boxed(lean_object* v_e_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0(v_e_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2(lean_object* v___x_376_, lean_object* v_as_377_, size_t v_i_378_, size_t v_stop_379_, lean_object* v_b_380_){
_start:
{
lean_object* v___y_382_; uint8_t v___x_386_; 
v___x_386_ = lean_usize_dec_eq(v_i_378_, v_stop_379_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_387_ = lean_array_uget_borrowed(v_as_377_, v_i_378_);
v___x_388_ = l_Lean_LocalContext_getFVar_x21(v___x_376_, v___x_387_);
v___x_389_ = l_Lean_LocalDecl_isLet(v___x_388_, v___x_386_);
lean_dec_ref(v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; 
lean_inc(v___x_387_);
v___x_390_ = lean_array_push(v_b_380_, v___x_387_);
v___y_382_ = v___x_390_;
goto v___jp_381_;
}
else
{
v___y_382_ = v_b_380_;
goto v___jp_381_;
}
}
else
{
return v_b_380_;
}
v___jp_381_:
{
size_t v___x_383_; size_t v___x_384_; 
v___x_383_ = ((size_t)1ULL);
v___x_384_ = lean_usize_add(v_i_378_, v___x_383_);
v_i_378_ = v___x_384_;
v_b_380_ = v___y_382_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2___boxed(lean_object* v___x_391_, lean_object* v_as_392_, lean_object* v_i_393_, lean_object* v_stop_394_, lean_object* v_b_395_){
_start:
{
size_t v_i_boxed_396_; size_t v_stop_boxed_397_; lean_object* v_res_398_; 
v_i_boxed_396_ = lean_unbox_usize(v_i_393_);
lean_dec(v_i_393_);
v_stop_boxed_397_ = lean_unbox_usize(v_stop_394_);
lean_dec(v_stop_394_);
v_res_398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2(v___x_391_, v_as_392_, v_i_boxed_396_, v_stop_boxed_397_, v_b_395_);
lean_dec_ref(v_as_392_);
lean_dec_ref(v___x_391_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3(lean_object* v_lctx_399_, lean_object* v_as_400_, size_t v_i_401_, size_t v_stop_402_, lean_object* v_b_403_){
_start:
{
lean_object* v___y_405_; uint8_t v___x_409_; 
v___x_409_ = lean_usize_dec_eq(v_i_401_, v_stop_402_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = lean_array_uget_borrowed(v_as_400_, v_i_401_);
v___x_411_ = l_Lean_LocalContext_contains(v_lctx_399_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; 
lean_inc(v___x_410_);
v___x_412_ = lean_array_push(v_b_403_, v___x_410_);
v___y_405_ = v___x_412_;
goto v___jp_404_;
}
else
{
v___y_405_ = v_b_403_;
goto v___jp_404_;
}
}
else
{
return v_b_403_;
}
v___jp_404_:
{
size_t v___x_406_; size_t v___x_407_; 
v___x_406_ = ((size_t)1ULL);
v___x_407_ = lean_usize_add(v_i_401_, v___x_406_);
v_i_401_ = v___x_407_;
v_b_403_ = v___y_405_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3___boxed(lean_object* v_lctx_413_, lean_object* v_as_414_, lean_object* v_i_415_, lean_object* v_stop_416_, lean_object* v_b_417_){
_start:
{
size_t v_i_boxed_418_; size_t v_stop_boxed_419_; lean_object* v_res_420_; 
v_i_boxed_418_ = lean_unbox_usize(v_i_415_);
lean_dec(v_i_415_);
v_stop_boxed_419_ = lean_unbox_usize(v_stop_416_);
lean_dec(v_stop_416_);
v_res_420_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3(v_lctx_413_, v_as_414_, v_i_boxed_418_, v_stop_boxed_419_, v_b_417_);
lean_dec_ref(v_as_414_);
lean_dec_ref(v_lctx_413_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1(size_t v_sz_421_, size_t v_i_422_, lean_object* v_bs_423_){
_start:
{
uint8_t v___x_424_; 
v___x_424_ = lean_usize_dec_lt(v_i_422_, v_sz_421_);
if (v___x_424_ == 0)
{
return v_bs_423_;
}
else
{
lean_object* v_v_425_; lean_object* v___x_426_; lean_object* v_bs_x27_427_; lean_object* v___x_428_; size_t v___x_429_; size_t v___x_430_; lean_object* v___x_431_; 
v_v_425_ = lean_array_uget(v_bs_423_, v_i_422_);
v___x_426_ = lean_unsigned_to_nat(0u);
v_bs_x27_427_ = lean_array_uset(v_bs_423_, v_i_422_, v___x_426_);
v___x_428_ = l_Lean_Expr_fvar___override(v_v_425_);
v___x_429_ = ((size_t)1ULL);
v___x_430_ = lean_usize_add(v_i_422_, v___x_429_);
v___x_431_ = lean_array_uset(v_bs_x27_427_, v_i_422_, v___x_428_);
v_i_422_ = v___x_430_;
v_bs_423_ = v___x_431_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1___boxed(lean_object* v_sz_433_, lean_object* v_i_434_, lean_object* v_bs_435_){
_start:
{
size_t v_sz_boxed_436_; size_t v_i_boxed_437_; lean_object* v_res_438_; 
v_sz_boxed_436_ = lean_unbox_usize(v_sz_433_);
lean_dec(v_sz_433_);
v_i_boxed_437_ = lean_unbox_usize(v_i_434_);
lean_dec(v_i_434_);
v_res_438_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1(v_sz_boxed_436_, v_i_boxed_437_, v_bs_435_);
return v_res_438_;
}
}
static lean_object* _init_l_Lean_Meta_mkFreshRevertedMVarAt___closed__1(void){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_441_ = ((lean_object*)(l_Lean_Meta_mkFreshRevertedMVarAt___closed__0));
v___x_442_ = lean_box(1);
v___x_443_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_442_, v___x_441_);
return v___x_443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshRevertedMVarAt(lean_object* v_lctx_444_, lean_object* v_linsts_445_, lean_object* v_ty_446_, uint8_t v_kind_447_, lean_object* v_userName_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_462_; uint8_t v___y_463_; lean_object* v_lctx_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___y_469_; uint8_t v___y_470_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__0___redArg(v_ty_446_, v_a_450_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
v_lctx_464_ = lean_ctor_get(v_a_449_, 2);
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = ((lean_object*)(l_Lean_Meta_mkFreshRevertedMVarAt___closed__0));
v___x_467_ = lean_obj_once(&l_Lean_Meta_mkFreshRevertedMVarAt___closed__1, &l_Lean_Meta_mkFreshRevertedMVarAt___closed__1_once, _init_l_Lean_Meta_mkFreshRevertedMVarAt___closed__1);
lean_inc(v___y_462_);
v___x_468_ = l_Lean_collectFVars(v___x_467_, v___y_462_);
{
struct lean_results_1 _res = l_Lean_CollectFVars_State_addDependencies(v___x_468_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
lean_object* v_fvarIds_471_; lean_object* v___y_472_; uint8_t v___y_473_; 
v_fvarIds_471_ = lean_ctor_get(v___y_469_, 2);
lean_inc_ref(v_fvarIds_471_);
lean_dec(v___y_469_);
{
struct lean_results_1 _res = l_Lean_Meta_sortFVarIds___redArg(v_fvarIds_471_, v_a_449_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
if (v___y_473_ == 0)
{
lean_object* v___y_475_; lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_488_ = lean_array_get_size(v___y_472_);
v___x_489_ = lean_nat_dec_lt(v___x_465_, v___x_488_);
if (v___x_489_ == 0)
{
lean_dec(v___y_472_);
v___y_475_ = v___x_466_;
goto v___jp_474_;
}
else
{
size_t v___x_490_; size_t v___x_491_; lean_object* v___x_492_; 
v___x_490_ = ((size_t)0ULL);
v___x_491_ = lean_usize_of_nat(v___x_488_);
v___x_492_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__3(v_lctx_444_, v___y_472_, v___x_490_, v___x_491_, v___x_466_);
lean_dec(v___y_472_);
v___y_475_ = v___x_492_;
goto v___jp_474_;
}
v___jp_474_:
{
size_t v_sz_476_; size_t v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; uint8_t v___x_480_; uint8_t v___x_481_; lean_object* v___y_482_; uint8_t v___y_483_; 
v_sz_476_ = lean_array_size(v___y_475_);
v___x_477_ = ((size_t)0ULL);
v___x_478_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__1(v_sz_476_, v___x_477_, v___y_475_);
v___x_479_ = 0;
v___x_480_ = 1;
v___x_481_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_478_, v___y_462_, v___x_479_, v___x_480_, v___x_480_, v___x_481_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = lean_array_get_size(v___x_478_);
v___x_485_ = lean_nat_dec_lt(v___x_465_, v___x_484_);
if (v___x_485_ == 0)
{
lean_dec_ref(v___x_478_);
v___y_455_ = v___y_482_;
v___y_456_ = v___x_466_;
goto v___jp_454_;
}
else
{
size_t v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_usize_of_nat(v___x_484_);
v___x_487_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_mkFreshRevertedMVarAt_spec__2(v_lctx_464_, v___x_478_, v___x_477_, v___x_486_, v___x_466_);
lean_dec_ref(v___x_478_);
v___y_455_ = v___y_482_;
v___y_456_ = v___x_487_;
goto v___jp_454_;
}
}
else
{
lean_dec_ref(v___x_478_);
lean_dec(v_userName_448_);
lean_dec_ref(v_linsts_445_);
lean_dec_ref(v_lctx_444_);
struct lean_results_1 _res = {v___y_482_, v___y_483_};
return _res;
}
}
}
else
{
uint8_t v_tag_493_; 
lean_dec(v___y_462_);
lean_dec(v_userName_448_);
lean_dec_ref(v_linsts_445_);
lean_dec_ref(v_lctx_444_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_472_, v_tag_493_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_dec(v___y_462_);
lean_dec(v_userName_448_);
lean_dec_ref(v_linsts_445_);
lean_dec_ref(v_lctx_444_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_469_, v_tag_494_};
return _res;
}
v___jp_454_:
{
lean_object* v___x_457_; lean_object* v___y_458_; uint8_t v___y_459_; 
v___x_457_ = lean_array_get_size(v___y_456_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_444_, v_linsts_445_, v___y_455_, v_kind_447_, v_userName_448_, v___x_457_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
if (v___y_459_ == 0)
{
lean_object* v___x_460_; uint8_t v_tag_461_; 
v___x_460_ = l_Lean_mkAppN(v___y_458_, v___y_456_);
lean_dec_ref(v___y_456_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
else
{
lean_dec_ref(v___y_456_);
struct lean_results_1 _res = {v___y_458_, v___y_459_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshRevertedMVarAt___boxed(lean_object* v_lctx_495_, lean_object* v_linsts_496_, lean_object* v_ty_497_, lean_object* v_kind_498_, lean_object* v_userName_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
uint8_t v_kind_boxed_505_; lean_object* v_res_506_; 
v_kind_boxed_505_ = lean_unbox(v_kind_498_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshRevertedMVarAt(v_lctx_495_, v_linsts_496_, v_ty_497_, v_kind_boxed_505_, v_userName_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
return v_res_506_;
}
}
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_CollectFVars(builtin);
}
#ifdef __cplusplus
}
#endif
