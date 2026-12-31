// Lean compiler output
// Module: Lake.Load.Workspace
// Imports: public import Lake.Load.Config public import Lake.Config.Workspace import Lake.Load.Resolve import Lake.Load.Package import Lake.Load.Lean.Eval import Lake.Load.Toml import Lake.Build.InitFacets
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
struct lean_results_1 l_Lake_Workspace_updateAndMaterialize(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_searchPathRef;
lean_object* l_Lake_Env_leanSearchPath(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lake_loadLakeConfig(lean_object*, lean_object*);
lean_object* l_Lake_resolveConfigFile(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_loadConfigFile___redArg(lean_object*, lean_object*);
lean_object* l_Lake_mkPackage(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_computeLakeCache(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lake_initFacetConfigs;
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lake_FacetConfigMap_insert(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
struct lean_results_1 l_Lake_Manifest_load_x3f(lean_object*);
struct lean_results_1 l_Lake_Workspace_materializeDeps(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_io_error_to_string(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_loadWorkspaceRoot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "[root]"};
static const lean_object* l_Lake_loadWorkspaceRoot___closed__0 = (const lean_object*)&l_Lake_loadWorkspaceRoot___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_loadWorkspaceRoot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_loadWorkspaceRoot___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_loadWorkspace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_loadWorkspace___closed__0 = (const lean_object*)&l_Lake_loadWorkspace___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_loadWorkspace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_loadWorkspace___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_updateManifest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_updateManifest___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; lean_object* v_name_7_; lean_object* v_config_8_; lean_object* v___x_9_; size_t v___x_10_; size_t v___x_11_; 
v___x_6_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
v_name_7_ = lean_ctor_get(v___x_6_, 0);
v_config_8_ = lean_ctor_get(v___x_6_, 1);
lean_inc(v_config_8_);
lean_inc(v_name_7_);
v___x_9_ = l_Lake_FacetConfigMap_insert(v_name_7_, v_config_8_, v_b_4_);
v___x_10_ = ((size_t)1ULL);
v___x_11_ = lean_usize_add(v_i_2_, v___x_10_);
v_i_2_ = v___x_11_;
v_b_4_ = v___x_9_;
goto _start;
}
else
{
return v_b_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1___boxed(lean_object* v_as_13_, lean_object* v_i_14_, lean_object* v_stop_15_, lean_object* v_b_16_){
_start:
{
size_t v_i_boxed_17_; size_t v_stop_boxed_18_; lean_object* v_res_19_; 
v_i_boxed_17_ = lean_unbox_usize(v_i_14_);
lean_dec(v_i_14_);
v_stop_boxed_18_ = lean_unbox_usize(v_stop_15_);
lean_dec(v_stop_15_);
v_res_19_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1(v_as_13_, v_i_boxed_17_, v_stop_boxed_18_, v_b_16_);
lean_dec_ref(v_as_13_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(lean_object* v_k_20_, lean_object* v_v_21_, lean_object* v_t_22_){
_start:
{
if (!lean_is_scalar(v_t_22_))
{
lean_object* v_size_23_; lean_object* v_k_24_; lean_object* v_v_25_; lean_object* v_l_26_; lean_object* v_r_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_289_; 
v_size_23_ = lean_ctor_get(v_t_22_, 0);
v_k_24_ = lean_ctor_get(v_t_22_, 1);
v_v_25_ = lean_ctor_get(v_t_22_, 2);
v_l_26_ = lean_ctor_get(v_t_22_, 3);
v_r_27_ = lean_ctor_get(v_t_22_, 4);
v_isSharedCheck_289_ = !lean_is_exclusive(v_t_22_);
if (v_isSharedCheck_289_ == 0)
{
v___x_29_ = v_t_22_;
v_isShared_30_ = v_isSharedCheck_289_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_r_27_);
lean_inc(v_l_26_);
lean_inc(v_v_25_);
lean_inc(v_k_24_);
lean_inc(v_size_23_);
lean_dec(v_t_22_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_289_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
uint8_t v___x_31_; 
v___x_31_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_20_, v_k_24_);
switch(v___x_31_)
{
case 0:
{
lean_object* v_impl_32_; lean_object* v___x_33_; 
lean_dec(v_size_23_);
v_impl_32_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(v_k_20_, v_v_21_, v_l_26_);
v___x_33_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_27_))
{
lean_object* v_size_34_; lean_object* v_size_35_; lean_object* v_k_36_; lean_object* v_v_37_; lean_object* v_l_38_; lean_object* v_r_39_; lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v___x_42_; 
v_size_34_ = lean_ctor_get(v_r_27_, 0);
v_size_35_ = lean_ctor_get(v_impl_32_, 0);
v_k_36_ = lean_ctor_get(v_impl_32_, 1);
v_v_37_ = lean_ctor_get(v_impl_32_, 2);
v_l_38_ = lean_ctor_get(v_impl_32_, 3);
v_r_39_ = lean_ctor_get(v_impl_32_, 4);
lean_inc(v_r_39_);
v___x_40_ = lean_unsigned_to_nat(3u);
v___x_41_ = lean_nat_mul(v___x_40_, v_size_34_);
v___x_42_ = lean_nat_dec_lt(v___x_41_, v_size_35_);
lean_dec(v___x_41_);
if (v___x_42_ == 0)
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_46_; 
lean_dec(v_r_39_);
v___x_43_ = lean_nat_add(v___x_33_, v_size_35_);
v___x_44_ = lean_nat_add(v___x_43_, v_size_34_);
lean_dec(v___x_43_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 3, v_impl_32_);
lean_ctor_set(v___x_29_, 0, v___x_44_);
v___x_46_ = v___x_29_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_47_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_47_, 3, v_impl_32_);
lean_ctor_set(v_reuseFailAlloc_47_, 4, v_r_27_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
else
{
lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_104_; 
lean_inc(v_l_38_);
lean_inc(v_v_37_);
lean_inc(v_k_36_);
lean_inc(v_size_35_);
v_isSharedCheck_104_ = !lean_is_exclusive(v_impl_32_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; lean_object* v_unused_106_; lean_object* v_unused_107_; lean_object* v_unused_108_; lean_object* v_unused_109_; 
v_unused_105_ = lean_ctor_get(v_impl_32_, 4);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_impl_32_, 3);
lean_dec(v_unused_106_);
v_unused_107_ = lean_ctor_get(v_impl_32_, 2);
lean_dec(v_unused_107_);
v_unused_108_ = lean_ctor_get(v_impl_32_, 1);
lean_dec(v_unused_108_);
v_unused_109_ = lean_ctor_get(v_impl_32_, 0);
lean_dec(v_unused_109_);
v___x_49_ = v_impl_32_;
v_isShared_50_ = v_isSharedCheck_104_;
goto v_resetjp_48_;
}
else
{
lean_dec(v_impl_32_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_104_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
lean_object* v_size_51_; lean_object* v_size_52_; lean_object* v_k_53_; lean_object* v_v_54_; lean_object* v_l_55_; lean_object* v_r_56_; lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; 
v_size_51_ = lean_ctor_get(v_l_38_, 0);
v_size_52_ = lean_ctor_get(v_r_39_, 0);
v_k_53_ = lean_ctor_get(v_r_39_, 1);
v_v_54_ = lean_ctor_get(v_r_39_, 2);
v_l_55_ = lean_ctor_get(v_r_39_, 3);
v_r_56_ = lean_ctor_get(v_r_39_, 4);
v___x_57_ = lean_unsigned_to_nat(2u);
v___x_58_ = lean_nat_mul(v___x_57_, v_size_51_);
v___x_59_ = lean_nat_dec_lt(v_size_52_, v___x_58_);
lean_dec(v___x_58_);
if (v___x_59_ == 0)
{
lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_88_; 
lean_inc(v_r_56_);
lean_inc(v_l_55_);
lean_inc(v_v_54_);
lean_inc(v_k_53_);
v_isSharedCheck_88_ = !lean_is_exclusive(v_r_39_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; lean_object* v_unused_90_; lean_object* v_unused_91_; lean_object* v_unused_92_; lean_object* v_unused_93_; 
v_unused_89_ = lean_ctor_get(v_r_39_, 4);
lean_dec(v_unused_89_);
v_unused_90_ = lean_ctor_get(v_r_39_, 3);
lean_dec(v_unused_90_);
v_unused_91_ = lean_ctor_get(v_r_39_, 2);
lean_dec(v_unused_91_);
v_unused_92_ = lean_ctor_get(v_r_39_, 1);
lean_dec(v_unused_92_);
v_unused_93_ = lean_ctor_get(v_r_39_, 0);
lean_dec(v_unused_93_);
v___x_61_ = v_r_39_;
v_isShared_62_ = v_isSharedCheck_88_;
goto v_resetjp_60_;
}
else
{
lean_dec(v_r_39_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_88_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___y_66_; lean_object* v___y_67_; lean_object* v___y_68_; lean_object* v___x_76_; lean_object* v___y_78_; 
v___x_63_ = lean_nat_add(v___x_33_, v_size_35_);
lean_dec(v_size_35_);
v___x_64_ = lean_nat_add(v___x_63_, v_size_34_);
lean_dec(v___x_63_);
v___x_76_ = lean_nat_add(v___x_33_, v_size_51_);
if (!lean_is_scalar(v_l_55_))
{
lean_object* v_size_86_; 
v_size_86_ = lean_ctor_get(v_l_55_, 0);
lean_inc(v_size_86_);
v___y_78_ = v_size_86_;
goto v___jp_77_;
}
else
{
lean_object* v___x_87_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v___y_78_ = v___x_87_;
goto v___jp_77_;
}
v___jp_65_:
{
lean_object* v___x_69_; lean_object* v___x_71_; 
v___x_69_ = lean_nat_add(v___y_66_, v___y_68_);
lean_dec(v___y_68_);
lean_dec(v___y_66_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 4, v_r_27_);
lean_ctor_set(v___x_61_, 3, v_r_56_);
lean_ctor_set(v___x_61_, 2, v_v_25_);
lean_ctor_set(v___x_61_, 1, v_k_24_);
lean_ctor_set(v___x_61_, 0, v___x_69_);
v___x_71_ = v___x_61_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_69_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_75_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_75_, 3, v_r_56_);
lean_ctor_set(v_reuseFailAlloc_75_, 4, v_r_27_);
v___x_71_ = v_reuseFailAlloc_75_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
lean_object* v___x_73_; 
if (v_isShared_50_ == 0)
{
lean_ctor_set(v___x_49_, 4, v___x_71_);
lean_ctor_set(v___x_49_, 3, v___y_67_);
lean_ctor_set(v___x_49_, 2, v_v_54_);
lean_ctor_set(v___x_49_, 1, v_k_53_);
lean_ctor_set(v___x_49_, 0, v___x_64_);
v___x_73_ = v___x_49_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_64_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_k_53_);
lean_ctor_set(v_reuseFailAlloc_74_, 2, v_v_54_);
lean_ctor_set(v_reuseFailAlloc_74_, 3, v___y_67_);
lean_ctor_set(v_reuseFailAlloc_74_, 4, v___x_71_);
v___x_73_ = v_reuseFailAlloc_74_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
return v___x_73_;
}
}
}
v___jp_77_:
{
lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_79_ = lean_nat_add(v___x_76_, v___y_78_);
lean_dec(v___y_78_);
lean_dec(v___x_76_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_l_55_);
lean_ctor_set(v___x_29_, 3, v_l_38_);
lean_ctor_set(v___x_29_, 2, v_v_37_);
lean_ctor_set(v___x_29_, 1, v_k_36_);
lean_ctor_set(v___x_29_, 0, v___x_79_);
v___x_81_ = v___x_29_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_k_36_);
lean_ctor_set(v_reuseFailAlloc_85_, 2, v_v_37_);
lean_ctor_set(v_reuseFailAlloc_85_, 3, v_l_38_);
lean_ctor_set(v_reuseFailAlloc_85_, 4, v_l_55_);
v___x_81_ = v_reuseFailAlloc_85_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_82_; 
v___x_82_ = lean_nat_add(v___x_33_, v_size_34_);
if (!lean_is_scalar(v_r_56_))
{
lean_object* v_size_83_; 
v_size_83_ = lean_ctor_get(v_r_56_, 0);
lean_inc(v_size_83_);
v___y_66_ = v___x_82_;
v___y_67_ = v___x_81_;
v___y_68_ = v_size_83_;
goto v___jp_65_;
}
else
{
lean_object* v___x_84_; 
v___x_84_ = lean_unsigned_to_nat(0u);
v___y_66_ = v___x_82_;
v___y_67_ = v___x_81_;
v___y_68_ = v___x_84_;
goto v___jp_65_;
}
}
}
}
}
else
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
v___x_94_ = lean_nat_add(v___x_33_, v_size_35_);
lean_dec(v_size_35_);
v___x_95_ = lean_nat_add(v___x_94_, v_size_34_);
lean_dec(v___x_94_);
v___x_96_ = lean_nat_add(v___x_33_, v_size_34_);
v___x_97_ = lean_nat_add(v___x_96_, v_size_52_);
lean_dec(v___x_96_);
if (v_isShared_50_ == 0)
{
lean_ctor_set(v___x_49_, 4, v_r_27_);
lean_ctor_set(v___x_49_, 3, v_r_39_);
lean_ctor_set(v___x_49_, 2, v_v_25_);
lean_ctor_set(v___x_49_, 1, v_k_24_);
lean_ctor_set(v___x_49_, 0, v___x_97_);
v___x_99_ = v___x_49_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_97_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_103_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_103_, 3, v_r_39_);
lean_ctor_set(v_reuseFailAlloc_103_, 4, v_r_27_);
v___x_99_ = v_reuseFailAlloc_103_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_101_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v___x_99_);
lean_ctor_set(v___x_29_, 3, v_l_38_);
lean_ctor_set(v___x_29_, 2, v_v_37_);
lean_ctor_set(v___x_29_, 1, v_k_36_);
lean_ctor_set(v___x_29_, 0, v___x_95_);
v___x_101_ = v___x_29_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v___x_95_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v_k_36_);
lean_ctor_set(v_reuseFailAlloc_102_, 2, v_v_37_);
lean_ctor_set(v_reuseFailAlloc_102_, 3, v_l_38_);
lean_ctor_set(v_reuseFailAlloc_102_, 4, v___x_99_);
v___x_101_ = v_reuseFailAlloc_102_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
return v___x_101_;
}
}
}
}
}
}
else
{
lean_object* v_l_110_; 
v_l_110_ = lean_ctor_get(v_impl_32_, 3);
if (!lean_is_scalar(v_l_110_))
{
lean_object* v_r_111_; lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_124_; 
lean_inc_ref(v_l_110_);
v_r_111_ = lean_ctor_get(v_impl_32_, 4);
v_k_112_ = lean_ctor_get(v_impl_32_, 1);
v_v_113_ = lean_ctor_get(v_impl_32_, 2);
v_isSharedCheck_124_ = !lean_is_exclusive(v_impl_32_);
if (v_isSharedCheck_124_ == 0)
{
lean_object* v_unused_125_; lean_object* v_unused_126_; 
v_unused_125_ = lean_ctor_get(v_impl_32_, 3);
lean_dec(v_unused_125_);
v_unused_126_ = lean_ctor_get(v_impl_32_, 0);
lean_dec(v_unused_126_);
v___x_115_ = v_impl_32_;
v_isShared_116_ = v_isSharedCheck_124_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_r_111_);
lean_inc(v_v_113_);
lean_inc(v_k_112_);
lean_dec(v_impl_32_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_124_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_117_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_111_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 3, v_r_111_);
lean_ctor_set(v___x_115_, 2, v_v_25_);
lean_ctor_set(v___x_115_, 1, v_k_24_);
lean_ctor_set(v___x_115_, 0, v___x_33_);
v___x_119_ = v___x_115_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v_r_111_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v_r_111_);
v___x_119_ = v_reuseFailAlloc_123_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
lean_object* v___x_121_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v___x_119_);
lean_ctor_set(v___x_29_, 3, v_l_110_);
lean_ctor_set(v___x_29_, 2, v_v_113_);
lean_ctor_set(v___x_29_, 1, v_k_112_);
lean_ctor_set(v___x_29_, 0, v___x_117_);
v___x_121_ = v___x_29_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_k_112_);
lean_ctor_set(v_reuseFailAlloc_122_, 2, v_v_113_);
lean_ctor_set(v_reuseFailAlloc_122_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_122_, 4, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
}
else
{
lean_object* v_r_127_; 
v_r_127_ = lean_ctor_get(v_impl_32_, 4);
lean_inc(v_r_127_);
if (!lean_is_scalar(v_r_127_))
{
lean_object* v_k_128_; lean_object* v_v_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_152_; 
lean_inc(v_l_110_);
v_k_128_ = lean_ctor_get(v_impl_32_, 1);
v_v_129_ = lean_ctor_get(v_impl_32_, 2);
v_isSharedCheck_152_ = !lean_is_exclusive(v_impl_32_);
if (v_isSharedCheck_152_ == 0)
{
lean_object* v_unused_153_; lean_object* v_unused_154_; lean_object* v_unused_155_; 
v_unused_153_ = lean_ctor_get(v_impl_32_, 4);
lean_dec(v_unused_153_);
v_unused_154_ = lean_ctor_get(v_impl_32_, 3);
lean_dec(v_unused_154_);
v_unused_155_ = lean_ctor_get(v_impl_32_, 0);
lean_dec(v_unused_155_);
v___x_131_ = v_impl_32_;
v_isShared_132_ = v_isSharedCheck_152_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_v_129_);
lean_inc(v_k_128_);
lean_dec(v_impl_32_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_152_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v_k_133_; lean_object* v_v_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_148_; 
v_k_133_ = lean_ctor_get(v_r_127_, 1);
v_v_134_ = lean_ctor_get(v_r_127_, 2);
v_isSharedCheck_148_ = !lean_is_exclusive(v_r_127_);
if (v_isSharedCheck_148_ == 0)
{
lean_object* v_unused_149_; lean_object* v_unused_150_; lean_object* v_unused_151_; 
v_unused_149_ = lean_ctor_get(v_r_127_, 4);
lean_dec(v_unused_149_);
v_unused_150_ = lean_ctor_get(v_r_127_, 3);
lean_dec(v_unused_150_);
v_unused_151_ = lean_ctor_get(v_r_127_, 0);
lean_dec(v_unused_151_);
v___x_136_ = v_r_127_;
v_isShared_137_ = v_isSharedCheck_148_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_v_134_);
lean_inc(v_k_133_);
lean_dec(v_r_127_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_148_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_unsigned_to_nat(3u);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v_l_110_);
lean_ctor_set(v___x_136_, 3, v_l_110_);
lean_ctor_set(v___x_136_, 2, v_v_129_);
lean_ctor_set(v___x_136_, 1, v_k_128_);
lean_ctor_set(v___x_136_, 0, v___x_33_);
v___x_140_ = v___x_136_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_k_128_);
lean_ctor_set(v_reuseFailAlloc_147_, 2, v_v_129_);
lean_ctor_set(v_reuseFailAlloc_147_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_147_, 4, v_l_110_);
v___x_140_ = v_reuseFailAlloc_147_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_142_; 
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 4, v_l_110_);
lean_ctor_set(v___x_131_, 2, v_v_25_);
lean_ctor_set(v___x_131_, 1, v_k_24_);
lean_ctor_set(v___x_131_, 0, v___x_33_);
v___x_142_ = v___x_131_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_146_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_146_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_146_, 4, v_l_110_);
v___x_142_ = v_reuseFailAlloc_146_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_144_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v___x_142_);
lean_ctor_set(v___x_29_, 3, v___x_140_);
lean_ctor_set(v___x_29_, 2, v_v_134_);
lean_ctor_set(v___x_29_, 1, v_k_133_);
lean_ctor_set(v___x_29_, 0, v___x_138_);
v___x_144_ = v___x_29_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_k_133_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v_v_134_);
lean_ctor_set(v_reuseFailAlloc_145_, 3, v___x_140_);
lean_ctor_set(v_reuseFailAlloc_145_, 4, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
}
}
}
else
{
lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_156_ = lean_unsigned_to_nat(2u);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_r_127_);
lean_ctor_set(v___x_29_, 3, v_impl_32_);
lean_ctor_set(v___x_29_, 0, v___x_156_);
v___x_158_ = v___x_29_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_159_, 3, v_impl_32_);
lean_ctor_set(v_reuseFailAlloc_159_, 4, v_r_127_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
}
}
case 1:
{
lean_object* v___x_161_; 
lean_dec(v_v_25_);
lean_dec(v_k_24_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 2, v_v_21_);
lean_ctor_set(v___x_29_, 1, v_k_20_);
v___x_161_ = v___x_29_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_size_23_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_20_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_21_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_l_26_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_r_27_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
case 2:
{
lean_object* v_impl_163_; lean_object* v___x_164_; 
lean_dec(v_size_23_);
v_impl_163_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(v_k_20_, v_v_21_, v_r_27_);
v___x_164_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_26_))
{
lean_object* v_size_165_; lean_object* v_size_166_; lean_object* v_k_167_; lean_object* v_v_168_; lean_object* v_l_169_; lean_object* v_r_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v_size_165_ = lean_ctor_get(v_l_26_, 0);
v_size_166_ = lean_ctor_get(v_impl_163_, 0);
v_k_167_ = lean_ctor_get(v_impl_163_, 1);
v_v_168_ = lean_ctor_get(v_impl_163_, 2);
v_l_169_ = lean_ctor_get(v_impl_163_, 3);
lean_inc(v_l_169_);
v_r_170_ = lean_ctor_get(v_impl_163_, 4);
v___x_171_ = lean_unsigned_to_nat(3u);
v___x_172_ = lean_nat_mul(v___x_171_, v_size_165_);
v___x_173_ = lean_nat_dec_lt(v___x_172_, v_size_166_);
lean_dec(v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_177_; 
lean_dec(v_l_169_);
v___x_174_ = lean_nat_add(v___x_164_, v_size_165_);
v___x_175_ = lean_nat_add(v___x_174_, v_size_166_);
lean_dec(v___x_174_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_impl_163_);
lean_ctor_set(v___x_29_, 0, v___x_175_);
v___x_177_ = v___x_29_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_178_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_178_, 3, v_l_26_);
lean_ctor_set(v_reuseFailAlloc_178_, 4, v_impl_163_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
else
{
lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_233_; 
lean_inc(v_r_170_);
lean_inc(v_v_168_);
lean_inc(v_k_167_);
lean_inc(v_size_166_);
v_isSharedCheck_233_ = !lean_is_exclusive(v_impl_163_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; lean_object* v_unused_235_; lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; 
v_unused_234_ = lean_ctor_get(v_impl_163_, 4);
lean_dec(v_unused_234_);
v_unused_235_ = lean_ctor_get(v_impl_163_, 3);
lean_dec(v_unused_235_);
v_unused_236_ = lean_ctor_get(v_impl_163_, 2);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_impl_163_, 1);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_impl_163_, 0);
lean_dec(v_unused_238_);
v___x_180_ = v_impl_163_;
v_isShared_181_ = v_isSharedCheck_233_;
goto v_resetjp_179_;
}
else
{
lean_dec(v_impl_163_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_233_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v_size_182_; lean_object* v_k_183_; lean_object* v_v_184_; lean_object* v_l_185_; lean_object* v_r_186_; lean_object* v_size_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v_size_182_ = lean_ctor_get(v_l_169_, 0);
v_k_183_ = lean_ctor_get(v_l_169_, 1);
v_v_184_ = lean_ctor_get(v_l_169_, 2);
v_l_185_ = lean_ctor_get(v_l_169_, 3);
v_r_186_ = lean_ctor_get(v_l_169_, 4);
v_size_187_ = lean_ctor_get(v_r_170_, 0);
v___x_188_ = lean_unsigned_to_nat(2u);
v___x_189_ = lean_nat_mul(v___x_188_, v_size_187_);
v___x_190_ = lean_nat_dec_lt(v_size_182_, v___x_189_);
lean_dec(v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_218_; 
lean_inc(v_r_186_);
lean_inc(v_l_185_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
v_isSharedCheck_218_ = !lean_is_exclusive(v_l_169_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; lean_object* v_unused_220_; lean_object* v_unused_221_; lean_object* v_unused_222_; lean_object* v_unused_223_; 
v_unused_219_ = lean_ctor_get(v_l_169_, 4);
lean_dec(v_unused_219_);
v_unused_220_ = lean_ctor_get(v_l_169_, 3);
lean_dec(v_unused_220_);
v_unused_221_ = lean_ctor_get(v_l_169_, 2);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_l_169_, 1);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_l_169_, 0);
lean_dec(v_unused_223_);
v___x_192_ = v_l_169_;
v_isShared_193_ = v_isSharedCheck_218_;
goto v_resetjp_191_;
}
else
{
lean_dec(v_l_169_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_218_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_208_; 
v___x_194_ = lean_nat_add(v___x_164_, v_size_165_);
v___x_195_ = lean_nat_add(v___x_194_, v_size_166_);
lean_dec(v_size_166_);
if (!lean_is_scalar(v_l_185_))
{
lean_object* v_size_216_; 
v_size_216_ = lean_ctor_get(v_l_185_, 0);
lean_inc(v_size_216_);
v___y_208_ = v_size_216_;
goto v___jp_207_;
}
else
{
lean_object* v___x_217_; 
v___x_217_ = lean_unsigned_to_nat(0u);
v___y_208_ = v___x_217_;
goto v___jp_207_;
}
v___jp_196_:
{
lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_200_ = lean_nat_add(v___y_198_, v___y_199_);
lean_dec(v___y_199_);
lean_dec(v___y_198_);
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 4, v_r_170_);
lean_ctor_set(v___x_192_, 3, v_r_186_);
lean_ctor_set(v___x_192_, 2, v_v_168_);
lean_ctor_set(v___x_192_, 1, v_k_167_);
lean_ctor_set(v___x_192_, 0, v___x_200_);
v___x_202_ = v___x_192_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_k_167_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_v_168_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v_r_186_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v_r_170_);
v___x_202_ = v_reuseFailAlloc_206_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___x_204_; 
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v___x_202_);
lean_ctor_set(v___x_180_, 3, v___y_197_);
lean_ctor_set(v___x_180_, 2, v_v_184_);
lean_ctor_set(v___x_180_, 1, v_k_183_);
lean_ctor_set(v___x_180_, 0, v___x_195_);
v___x_204_ = v___x_180_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_195_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_205_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_205_, 3, v___y_197_);
lean_ctor_set(v_reuseFailAlloc_205_, 4, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
v___jp_207_:
{
lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_209_ = lean_nat_add(v___x_194_, v___y_208_);
lean_dec(v___y_208_);
lean_dec(v___x_194_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_l_185_);
lean_ctor_set(v___x_29_, 0, v___x_209_);
v___x_211_ = v___x_29_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_215_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_215_, 3, v_l_26_);
lean_ctor_set(v_reuseFailAlloc_215_, 4, v_l_185_);
v___x_211_ = v_reuseFailAlloc_215_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; 
v___x_212_ = lean_nat_add(v___x_164_, v_size_187_);
if (!lean_is_scalar(v_r_186_))
{
lean_object* v_size_213_; 
v_size_213_ = lean_ctor_get(v_r_186_, 0);
lean_inc(v_size_213_);
v___y_197_ = v___x_211_;
v___y_198_ = v___x_212_;
v___y_199_ = v_size_213_;
goto v___jp_196_;
}
else
{
lean_object* v___x_214_; 
v___x_214_ = lean_unsigned_to_nat(0u);
v___y_197_ = v___x_211_;
v___y_198_ = v___x_212_;
v___y_199_ = v___x_214_;
goto v___jp_196_;
}
}
}
}
}
else
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_224_ = lean_nat_add(v___x_164_, v_size_165_);
v___x_225_ = lean_nat_add(v___x_224_, v_size_166_);
lean_dec(v_size_166_);
v___x_226_ = lean_nat_add(v___x_224_, v_size_182_);
lean_dec(v___x_224_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v_l_169_);
lean_ctor_set(v___x_180_, 3, v_l_26_);
lean_ctor_set(v___x_180_, 2, v_v_25_);
lean_ctor_set(v___x_180_, 1, v_k_24_);
lean_ctor_set(v___x_180_, 0, v___x_226_);
v___x_228_ = v___x_180_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_l_26_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_l_169_);
v___x_228_ = v_reuseFailAlloc_232_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_230_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_r_170_);
lean_ctor_set(v___x_29_, 3, v___x_228_);
lean_ctor_set(v___x_29_, 2, v_v_168_);
lean_ctor_set(v___x_29_, 1, v_k_167_);
lean_ctor_set(v___x_29_, 0, v___x_225_);
v___x_230_ = v___x_29_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_k_167_);
lean_ctor_set(v_reuseFailAlloc_231_, 2, v_v_168_);
lean_ctor_set(v_reuseFailAlloc_231_, 3, v___x_228_);
lean_ctor_set(v_reuseFailAlloc_231_, 4, v_r_170_);
v___x_230_ = v_reuseFailAlloc_231_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
return v___x_230_;
}
}
}
}
}
}
else
{
lean_object* v_l_239_; 
v_l_239_ = lean_ctor_get(v_impl_163_, 3);
lean_inc(v_l_239_);
if (!lean_is_scalar(v_l_239_))
{
lean_object* v_r_240_; lean_object* v_k_241_; lean_object* v_v_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_265_; 
v_r_240_ = lean_ctor_get(v_impl_163_, 4);
v_k_241_ = lean_ctor_get(v_impl_163_, 1);
v_v_242_ = lean_ctor_get(v_impl_163_, 2);
v_isSharedCheck_265_ = !lean_is_exclusive(v_impl_163_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; lean_object* v_unused_267_; 
v_unused_266_ = lean_ctor_get(v_impl_163_, 3);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_impl_163_, 0);
lean_dec(v_unused_267_);
v___x_244_ = v_impl_163_;
v_isShared_245_ = v_isSharedCheck_265_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_r_240_);
lean_inc(v_v_242_);
lean_inc(v_k_241_);
lean_dec(v_impl_163_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_265_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v_k_246_; lean_object* v_v_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_261_; 
v_k_246_ = lean_ctor_get(v_l_239_, 1);
v_v_247_ = lean_ctor_get(v_l_239_, 2);
v_isSharedCheck_261_ = !lean_is_exclusive(v_l_239_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; lean_object* v_unused_264_; 
v_unused_262_ = lean_ctor_get(v_l_239_, 4);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_l_239_, 3);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_l_239_, 0);
lean_dec(v_unused_264_);
v___x_249_ = v_l_239_;
v_isShared_250_ = v_isSharedCheck_261_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_v_247_);
lean_inc(v_k_246_);
lean_dec(v_l_239_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_261_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_251_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_240_, 2);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 4, v_r_240_);
lean_ctor_set(v___x_249_, 3, v_r_240_);
lean_ctor_set(v___x_249_, 2, v_v_25_);
lean_ctor_set(v___x_249_, 1, v_k_24_);
lean_ctor_set(v___x_249_, 0, v___x_164_);
v___x_253_ = v___x_249_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_r_240_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_r_240_);
v___x_253_ = v_reuseFailAlloc_260_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_255_; 
lean_inc(v_r_240_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 3, v_r_240_);
lean_ctor_set(v___x_244_, 0, v___x_164_);
v___x_255_ = v___x_244_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_241_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_242_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_r_240_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_r_240_);
v___x_255_ = v_reuseFailAlloc_259_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
lean_object* v___x_257_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v___x_255_);
lean_ctor_set(v___x_29_, 3, v___x_253_);
lean_ctor_set(v___x_29_, 2, v_v_247_);
lean_ctor_set(v___x_29_, 1, v_k_246_);
lean_ctor_set(v___x_29_, 0, v___x_251_);
v___x_257_ = v___x_29_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_k_246_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_v_247_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v___x_255_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
}
}
}
}
else
{
lean_object* v_r_268_; 
v_r_268_ = lean_ctor_get(v_impl_163_, 4);
lean_inc(v_r_268_);
if (!lean_is_scalar(v_r_268_))
{
lean_object* v_k_269_; lean_object* v_v_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_281_; 
v_k_269_ = lean_ctor_get(v_impl_163_, 1);
v_v_270_ = lean_ctor_get(v_impl_163_, 2);
v_isSharedCheck_281_ = !lean_is_exclusive(v_impl_163_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; lean_object* v_unused_283_; lean_object* v_unused_284_; 
v_unused_282_ = lean_ctor_get(v_impl_163_, 4);
lean_dec(v_unused_282_);
v_unused_283_ = lean_ctor_get(v_impl_163_, 3);
lean_dec(v_unused_283_);
v_unused_284_ = lean_ctor_get(v_impl_163_, 0);
lean_dec(v_unused_284_);
v___x_272_ = v_impl_163_;
v_isShared_273_ = v_isSharedCheck_281_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_v_270_);
lean_inc(v_k_269_);
lean_dec(v_impl_163_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_281_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_274_ = lean_unsigned_to_nat(3u);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 4, v_l_239_);
lean_ctor_set(v___x_272_, 2, v_v_25_);
lean_ctor_set(v___x_272_, 1, v_k_24_);
lean_ctor_set(v___x_272_, 0, v___x_164_);
v___x_276_ = v___x_272_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v_l_239_);
lean_ctor_set(v_reuseFailAlloc_280_, 4, v_l_239_);
v___x_276_ = v_reuseFailAlloc_280_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_278_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_r_268_);
lean_ctor_set(v___x_29_, 3, v___x_276_);
lean_ctor_set(v___x_29_, 2, v_v_270_);
lean_ctor_set(v___x_29_, 1, v_k_269_);
lean_ctor_set(v___x_29_, 0, v___x_274_);
v___x_278_ = v___x_29_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_k_269_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_v_270_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_279_, 4, v_r_268_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
else
{
lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_285_ = lean_unsigned_to_nat(2u);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v_impl_163_);
lean_ctor_set(v___x_29_, 3, v_r_268_);
lean_ctor_set(v___x_29_, 0, v___x_285_);
v___x_287_ = v___x_29_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_k_24_);
lean_ctor_set(v_reuseFailAlloc_288_, 2, v_v_25_);
lean_ctor_set(v_reuseFailAlloc_288_, 3, v_r_268_);
lean_ctor_set(v_reuseFailAlloc_288_, 4, v_impl_163_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
lean_ctor_set(v___x_291_, 1, v_k_20_);
lean_ctor_set(v___x_291_, 2, v_v_21_);
lean_ctor_set(v___x_291_, 3, v_t_22_);
lean_ctor_set(v___x_291_, 4, v_t_22_);
return v___x_291_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_loadWorkspaceRoot(lean_object* v_config_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_lakeEnv_296_; lean_object* v_lakeArgs_x3f_297_; lean_object* v_wsDir_298_; lean_object* v_pkgName_299_; lean_object* v_relPkgDir_300_; lean_object* v_pkgDir_301_; lean_object* v_relConfigFile_302_; lean_object* v_configFile_303_; lean_object* v_configLang_x3f_304_; lean_object* v_relManifestFile_305_; lean_object* v_packageOverrides_306_; lean_object* v_lakeOpts_307_; lean_object* v_leanOpts_308_; uint8_t v_reconfigure_309_; uint8_t v_updateDeps_310_; uint8_t v_updateToolchain_311_; lean_object* v_scope_312_; lean_object* v_remoteUrl_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_388_; 
v_lakeEnv_296_ = lean_ctor_get(v_config_293_, 0);
v_lakeArgs_x3f_297_ = lean_ctor_get(v_config_293_, 1);
v_wsDir_298_ = lean_ctor_get(v_config_293_, 2);
v_pkgName_299_ = lean_ctor_get(v_config_293_, 4);
v_relPkgDir_300_ = lean_ctor_get(v_config_293_, 5);
v_pkgDir_301_ = lean_ctor_get(v_config_293_, 6);
v_relConfigFile_302_ = lean_ctor_get(v_config_293_, 7);
v_configFile_303_ = lean_ctor_get(v_config_293_, 8);
v_configLang_x3f_304_ = lean_ctor_get(v_config_293_, 9);
v_relManifestFile_305_ = lean_ctor_get(v_config_293_, 10);
v_packageOverrides_306_ = lean_ctor_get(v_config_293_, 11);
v_lakeOpts_307_ = lean_ctor_get(v_config_293_, 12);
v_leanOpts_308_ = lean_ctor_get(v_config_293_, 13);
v_reconfigure_309_ = lean_ctor_get_uint8(v_config_293_, sizeof(void*)*16);
v_updateDeps_310_ = lean_ctor_get_uint8(v_config_293_, sizeof(void*)*16 + 1);
v_updateToolchain_311_ = lean_ctor_get_uint8(v_config_293_, sizeof(void*)*16 + 2);
v_scope_312_ = lean_ctor_get(v_config_293_, 14);
v_remoteUrl_313_ = lean_ctor_get(v_config_293_, 15);
v_isSharedCheck_388_ = !lean_is_exclusive(v_config_293_);
if (v_isSharedCheck_388_ == 0)
{
lean_object* v_unused_389_; 
v_unused_389_ = lean_ctor_get(v_config_293_, 3);
lean_dec(v_unused_389_);
v___x_315_ = v_config_293_;
v_isShared_316_ = v_isSharedCheck_388_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_remoteUrl_313_);
lean_inc(v_scope_312_);
lean_inc(v_leanOpts_308_);
lean_inc(v_lakeOpts_307_);
lean_inc(v_packageOverrides_306_);
lean_inc(v_relManifestFile_305_);
lean_inc(v_configLang_x3f_304_);
lean_inc(v_configFile_303_);
lean_inc(v_relConfigFile_302_);
lean_inc(v_pkgDir_301_);
lean_inc(v_relPkgDir_300_);
lean_inc(v_pkgName_299_);
lean_inc(v_wsDir_298_);
lean_inc(v_lakeArgs_x3f_297_);
lean_inc(v_lakeEnv_296_);
lean_dec(v_config_293_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_388_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_317_ = l_Lean_searchPathRef;
v___x_318_ = l_Lake_Env_leanSearchPath(v_lakeEnv_296_);
v___x_319_ = lean_st_ref_swap(v___x_317_, v___x_318_);
lean_dec(v___x_319_);
lean_inc_ref(v_lakeEnv_296_);
v___x_320_ = l_Lake_loadLakeConfig(v_lakeEnv_296_, v_a_294_);
if (lean_ptr_tag(v___x_320_) == 0)
{
lean_object* v_a_321_; lean_object* v_a_322_; lean_object* v___x_323_; lean_object* v___x_325_; 
v_a_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc(v_a_321_);
v_a_322_ = lean_ctor_get(v___x_320_, 1);
lean_inc(v_a_322_);
lean_dec_ref_known(v___x_320_, 2);
v___x_323_ = lean_unsigned_to_nat(0u);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 3, v___x_323_);
v___x_325_ = v___x_315_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_lakeEnv_296_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_lakeArgs_x3f_297_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_wsDir_298_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_pkgName_299_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_relPkgDir_300_);
lean_ctor_set(v_reuseFailAlloc_378_, 6, v_pkgDir_301_);
lean_ctor_set(v_reuseFailAlloc_378_, 7, v_relConfigFile_302_);
lean_ctor_set(v_reuseFailAlloc_378_, 8, v_configFile_303_);
lean_ctor_set(v_reuseFailAlloc_378_, 9, v_configLang_x3f_304_);
lean_ctor_set(v_reuseFailAlloc_378_, 10, v_relManifestFile_305_);
lean_ctor_set(v_reuseFailAlloc_378_, 11, v_packageOverrides_306_);
lean_ctor_set(v_reuseFailAlloc_378_, 12, v_lakeOpts_307_);
lean_ctor_set(v_reuseFailAlloc_378_, 13, v_leanOpts_308_);
lean_ctor_set(v_reuseFailAlloc_378_, 14, v_scope_312_);
lean_ctor_set(v_reuseFailAlloc_378_, 15, v_remoteUrl_313_);
lean_ctor_set_uint8(v_reuseFailAlloc_378_, sizeof(void*)*16, v_reconfigure_309_);
lean_ctor_set_uint8(v_reuseFailAlloc_378_, sizeof(void*)*16 + 1, v_updateDeps_310_);
lean_ctor_set_uint8(v_reuseFailAlloc_378_, sizeof(void*)*16 + 2, v_updateToolchain_311_);
v___x_325_ = v_reuseFailAlloc_378_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lake_loadWorkspaceRoot___closed__0));
v___x_327_ = l_Lake_resolveConfigFile(v___x_326_, v___x_325_, v_a_322_);
if (lean_ptr_tag(v___x_327_) == 0)
{
lean_object* v_a_328_; lean_object* v_a_329_; lean_object* v___x_330_; 
v_a_328_ = lean_ctor_get(v___x_327_, 0);
lean_inc_n(v_a_328_, 2);
v_a_329_ = lean_ctor_get(v___x_327_, 1);
lean_inc(v_a_329_);
lean_dec_ref_known(v___x_327_, 2);
v___x_330_ = l_Lake_loadConfigFile___redArg(v_a_328_, v_a_329_);
if (lean_ptr_tag(v___x_330_) == 0)
{
lean_object* v_a_331_; lean_object* v_a_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_359_; 
v_a_331_ = lean_ctor_get(v___x_330_, 0);
v_a_332_ = lean_ctor_get(v___x_330_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_359_ == 0)
{
v___x_334_ = v___x_330_;
v_isShared_335_ = v_isSharedCheck_359_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_a_332_);
lean_inc(v_a_331_);
lean_dec(v___x_330_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_359_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v_facetDecls_336_; lean_object* v___x_337_; lean_object* v___y_339_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v_facetDecls_336_ = lean_ctor_get(v_a_331_, 2);
lean_inc_ref(v_facetDecls_336_);
v___x_337_ = l_Lake_mkPackage(v_a_328_, v_a_331_, v___x_323_);
v___x_353_ = l_Lake_initFacetConfigs;
v___x_354_ = lean_array_get_size(v_facetDecls_336_);
v___x_355_ = lean_nat_dec_lt(v___x_323_, v___x_354_);
if (v___x_355_ == 0)
{
lean_dec_ref(v_facetDecls_336_);
v___y_339_ = v___x_353_;
goto v___jp_338_;
}
else
{
size_t v___x_356_; size_t v___x_357_; lean_object* v___x_358_; 
v___x_356_ = ((size_t)0ULL);
v___x_357_ = lean_usize_of_nat(v___x_354_);
v___x_358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspaceRoot_spec__1(v_facetDecls_336_, v___x_356_, v___x_357_, v___x_353_);
lean_dec_ref(v_facetDecls_336_);
v___y_339_ = v___x_358_;
goto v___jp_338_;
}
v___jp_338_:
{
lean_object* v_lakeEnv_340_; lean_object* v_lakeArgs_x3f_341_; lean_object* v_keyName_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_351_; 
v_lakeEnv_340_ = lean_ctor_get(v_a_328_, 0);
lean_inc_ref(v_lakeEnv_340_);
v_lakeArgs_x3f_341_ = lean_ctor_get(v_a_328_, 1);
lean_inc(v_lakeArgs_x3f_341_);
lean_dec(v_a_328_);
v_keyName_342_ = lean_ctor_get(v___x_337_, 2);
lean_inc(v_keyName_342_);
lean_inc_ref_n(v___x_337_, 2);
v___x_343_ = l_Lake_computeLakeCache(v___x_337_, v_lakeEnv_340_);
v___x_344_ = lean_unsigned_to_nat(1u);
v___x_345_ = lean_mk_empty_array_with_capacity(v___x_344_);
v___x_346_ = lean_array_push(v___x_345_, v___x_337_);
v___x_347_ = lean_box(1);
v___x_348_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(v_keyName_342_, v___x_337_, v___x_347_);
v___x_349_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_349_, 0, v_lakeEnv_340_);
lean_ctor_set(v___x_349_, 1, v_a_321_);
lean_ctor_set(v___x_349_, 2, v___x_343_);
lean_ctor_set(v___x_349_, 3, v_lakeArgs_x3f_341_);
lean_ctor_set(v___x_349_, 4, v___x_346_);
lean_ctor_set(v___x_349_, 5, v___x_348_);
lean_ctor_set(v___x_349_, 6, v___y_339_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 0, v___x_349_);
v___x_351_ = v___x_334_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_a_332_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
else
{
lean_object* v_a_360_; lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_368_; 
lean_dec(v_a_328_);
lean_dec(v_a_321_);
v_a_360_ = lean_ctor_get(v___x_330_, 0);
v_a_361_ = lean_ctor_get(v___x_330_, 1);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_368_ == 0)
{
v___x_363_ = v___x_330_;
v_isShared_364_ = v_isSharedCheck_368_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_inc(v_a_360_);
lean_dec(v___x_330_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_368_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_364_ == 0)
{
v___x_366_ = v___x_363_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_a_360_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_a_361_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
else
{
lean_object* v_a_369_; lean_object* v_a_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_377_; 
lean_dec(v_a_321_);
v_a_369_ = lean_ctor_get(v___x_327_, 0);
v_a_370_ = lean_ctor_get(v___x_327_, 1);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_327_);
if (v_isSharedCheck_377_ == 0)
{
v___x_372_ = v___x_327_;
v_isShared_373_ = v_isSharedCheck_377_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_a_370_);
lean_inc(v_a_369_);
lean_dec(v___x_327_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_377_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_375_; 
if (v_isShared_373_ == 0)
{
v___x_375_ = v___x_372_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_a_369_);
lean_ctor_set(v_reuseFailAlloc_376_, 1, v_a_370_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
return v___x_375_;
}
}
}
}
}
else
{
lean_object* v_a_379_; lean_object* v_a_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_387_; 
lean_del_object(v___x_315_);
lean_dec_ref(v_remoteUrl_313_);
lean_dec_ref(v_scope_312_);
lean_dec_ref(v_leanOpts_308_);
lean_dec(v_lakeOpts_307_);
lean_dec_ref(v_packageOverrides_306_);
lean_dec_ref(v_relManifestFile_305_);
lean_dec(v_configLang_x3f_304_);
lean_dec_ref(v_configFile_303_);
lean_dec_ref(v_relConfigFile_302_);
lean_dec_ref(v_pkgDir_301_);
lean_dec_ref(v_relPkgDir_300_);
lean_dec(v_pkgName_299_);
lean_dec_ref(v_wsDir_298_);
lean_dec(v_lakeArgs_x3f_297_);
lean_dec_ref(v_lakeEnv_296_);
v_a_379_ = lean_ctor_get(v___x_320_, 0);
v_a_380_ = lean_ctor_get(v___x_320_, 1);
v_isSharedCheck_387_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_387_ == 0)
{
v___x_382_ = v___x_320_;
v_isShared_383_ = v_isSharedCheck_387_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_a_380_);
lean_inc(v_a_379_);
lean_dec(v___x_320_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_387_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_385_; 
if (v_isShared_383_ == 0)
{
v___x_385_ = v___x_382_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_a_379_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_a_380_);
v___x_385_ = v_reuseFailAlloc_386_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
return v___x_385_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_loadWorkspaceRoot___boxed(lean_object* v_config_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lake_loadWorkspaceRoot(v_config_390_, v_a_391_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0(lean_object* v_00_u03b2_394_, lean_object* v_k_395_, lean_object* v_v_396_, lean_object* v_t_397_, lean_object* v_hl_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_loadWorkspaceRoot_spec__0___redArg(v_k_395_, v_v_396_, v_t_397_);
return v___x_399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(lean_object* v_as_400_, size_t v_i_401_, size_t v_stop_402_, lean_object* v_b_403_, lean_object* v___y_404_){
_start:
{
uint8_t v___x_406_; 
v___x_406_ = lean_usize_dec_eq(v_i_401_, v_stop_402_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; size_t v___x_409_; size_t v___x_410_; 
v___x_407_ = lean_array_uget_borrowed(v_as_400_, v_i_401_);
lean_inc_ref(v___y_404_);
lean_inc(v___x_407_);
v___x_408_ = lean_apply_2(v___y_404_, v___x_407_, lean_box(0));
v___x_409_ = ((size_t)1ULL);
v___x_410_ = lean_usize_add(v_i_401_, v___x_409_);
v_i_401_ = v___x_410_;
v_b_403_ = v___x_408_;
goto _start;
}
else
{
uint8_t v_tag_413_; 
v_tag_413_ = 0;
struct lean_results_1 _res = {v_b_403_, v_tag_413_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0___boxed(lean_object* v_as_414_, lean_object* v_i_415_, lean_object* v_stop_416_, lean_object* v_b_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
size_t v_i_boxed_420_; size_t v_stop_boxed_421_; lean_object* v_res_422_; 
v_i_boxed_420_ = lean_unbox_usize(v_i_415_);
lean_dec(v_i_415_);
v_stop_boxed_421_ = lean_unbox_usize(v_stop_416_);
lean_dec(v_stop_416_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(v_as_414_, v_i_boxed_420_, v_stop_boxed_421_, v_b_417_, v___y_418_);
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
lean_dec_ref(v___y_418_);
lean_dec_ref(v_as_414_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_loadWorkspace(lean_object* v_config_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_packageOverrides_428_; lean_object* v_leanOpts_429_; uint8_t v_reconfigure_430_; uint8_t v_updateDeps_431_; uint8_t v_updateToolchain_432_; lean_object* v_a_434_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v_packageOverrides_428_ = lean_ctor_get(v_config_425_, 11);
lean_inc_ref(v_packageOverrides_428_);
v_leanOpts_429_ = lean_ctor_get(v_config_425_, 13);
lean_inc_ref(v_leanOpts_429_);
v_reconfigure_430_ = lean_ctor_get_uint8(v_config_425_, sizeof(void*)*16);
v_updateDeps_431_ = lean_ctor_get_uint8(v_config_425_, sizeof(void*)*16 + 1);
v_updateToolchain_432_ = lean_ctor_get_uint8(v_config_425_, sizeof(void*)*16 + 2);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = ((lean_object*)(l_Lake_loadWorkspace___closed__0));
v___x_460_ = l_Lake_loadWorkspaceRoot(v_config_425_, v___x_459_);
if (lean_ptr_tag(v___x_460_) == 0)
{
lean_object* v_a_461_; lean_object* v_a_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v_a_461_ = lean_ctor_get(v___x_460_, 0);
lean_inc(v_a_461_);
v_a_462_ = lean_ctor_get(v___x_460_, 1);
lean_inc(v_a_462_);
lean_dec_ref_known(v___x_460_, 2);
v___x_463_ = lean_array_get_size(v_a_462_);
v___x_464_ = lean_nat_dec_lt(v___x_458_, v___x_463_);
if (v___x_464_ == 0)
{
lean_dec(v_a_462_);
v_a_434_ = v_a_461_;
goto v___jp_433_;
}
else
{
lean_object* v___x_465_; size_t v___x_466_; size_t v___x_467_; lean_object* v___y_468_; uint8_t v___y_469_; 
v___x_465_ = lean_box(0);
v___x_466_ = ((size_t)0ULL);
v___x_467_ = lean_usize_of_nat(v___x_463_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(v_a_462_, v___x_466_, v___x_467_, v___x_465_, v_a_426_);
v___y_468_ = _res.v0;
v___y_469_ = _res.v1;
}
lean_dec(v_a_462_);
if (v___y_469_ == 0)
{
lean_dec(v___y_468_);
v_a_434_ = v_a_461_;
goto v___jp_433_;
}
else
{
uint8_t v_tag_470_; 
lean_dec(v_a_461_);
lean_dec_ref(v_leanOpts_429_);
lean_dec_ref(v_packageOverrides_428_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_468_, v_tag_470_};
return _res;
}
}
}
else
{
lean_object* v_a_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
lean_dec_ref(v_leanOpts_429_);
lean_dec_ref(v_packageOverrides_428_);
v_a_471_ = lean_ctor_get(v___x_460_, 1);
lean_inc(v_a_471_);
lean_dec_ref_known(v___x_460_, 2);
v___x_472_ = lean_array_get_size(v_a_471_);
v___x_473_ = lean_nat_dec_lt(v___x_458_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; uint8_t v_tag_475_; 
lean_dec(v_a_471_);
v___x_474_ = lean_box(0);
v_tag_475_ = 1;
struct lean_results_1 _res = {v___x_474_, v_tag_475_};
return _res;
}
else
{
lean_object* v___x_476_; size_t v___x_477_; size_t v___x_478_; lean_object* v___y_479_; uint8_t v___y_480_; 
v___x_476_ = lean_box(0);
v___x_477_ = ((size_t)0ULL);
v___x_478_ = lean_usize_of_nat(v___x_472_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(v_a_471_, v___x_477_, v___x_478_, v___x_476_, v_a_426_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
lean_dec(v_a_471_);
if (v___y_480_ == 0)
{
uint8_t v_tag_481_; 
lean_dec(v___y_479_);
v_tag_481_ = 1;
struct lean_results_1 _res = {v___x_476_, v_tag_481_};
return _res;
}
else
{
uint8_t v_tag_482_; 
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_479_, v_tag_482_};
return _res;
}
}
}
v___jp_433_:
{
if (v_updateDeps_431_ == 0)
{
lean_object* v_packages_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v_dir_438_; lean_object* v_relManifestFile_439_; lean_object* v___x_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v_packages_435_ = lean_ctor_get(v_a_434_, 4);
v___x_436_ = lean_unsigned_to_nat(0u);
v___x_437_ = lean_array_fget_borrowed(v_packages_435_, v___x_436_);
v_dir_438_ = lean_ctor_get(v___x_437_, 4);
v_relManifestFile_439_ = lean_ctor_get(v___x_437_, 9);
lean_inc_ref(v_relManifestFile_439_);
lean_inc_ref(v_dir_438_);
v___x_440_ = l_Lake_joinRelative(v_dir_438_, v_relManifestFile_439_);
{
struct lean_results_1 _res = l_Lake_Manifest_load_x3f(v___x_440_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
if (lean_obj_tag(v___y_441_) == 1)
{
lean_object* v_val_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
v_val_443_ = lean_ctor_get(v___y_441_, 0);
lean_inc(v_val_443_);
lean_dec_ref_known(v___y_441_, 1);
{
struct lean_results_1 _res = l_Lake_Workspace_materializeDeps(v_a_434_, v_val_443_, v_leanOpts_429_, v_reconfigure_430_, v_packageOverrides_428_, v_a_426_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
lean_dec_ref(v_packageOverrides_428_);
struct lean_results_1 _res = {v___y_444_, v___y_445_};
return _res;
}
else
{
lean_object* v___x_446_; 
lean_dec(v___y_441_);
lean_dec_ref(v_packageOverrides_428_);
v___x_446_ = l_Lean_NameSet_empty;
return l_Lake_Workspace_updateAndMaterialize(v_a_434_, v___x_446_, v_leanOpts_429_, v_updateToolchain_432_, v_a_426_);
}
}
else
{
lean_object* v___x_449_; uint8_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v_tag_454_; 
lean_dec_ref(v_a_434_);
lean_dec_ref(v_leanOpts_429_);
lean_dec_ref(v_packageOverrides_428_);
v___x_449_ = lean_io_error_to_string(v___y_441_);
v___x_450_ = 3;
v___x_451_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_451_, 0, v___x_449_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*1, v___x_450_);
lean_inc_ref(v_a_426_);
v___x_452_ = lean_apply_2(v_a_426_, v___x_451_, lean_box(0));
v___x_453_ = lean_box(0);
v_tag_454_ = 1;
struct lean_results_1 _res = {v___x_453_, v_tag_454_};
return _res;
}
}
else
{
lean_object* v___x_455_; 
lean_dec_ref(v_packageOverrides_428_);
v___x_455_ = l_Lean_NameSet_empty;
return l_Lake_Workspace_updateAndMaterialize(v_a_434_, v___x_455_, v_leanOpts_429_, v_updateToolchain_432_, v_a_426_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_loadWorkspace___boxed(lean_object* v_config_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l_Lake_loadWorkspace(v_config_483_, v_a_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec_ref(v_a_484_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_updateManifest(lean_object* v_config_487_, lean_object* v_toUpdate_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_leanOpts_491_; uint8_t v_updateToolchain_492_; lean_object* v_a_494_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v_leanOpts_491_ = lean_ctor_get(v_config_487_, 13);
lean_inc_ref(v_leanOpts_491_);
v_updateToolchain_492_ = lean_ctor_get_uint8(v_config_487_, sizeof(void*)*16 + 2);
v___x_500_ = lean_unsigned_to_nat(0u);
v___x_501_ = ((lean_object*)(l_Lake_loadWorkspace___closed__0));
v___x_502_ = l_Lake_loadWorkspaceRoot(v_config_487_, v___x_501_);
if (lean_ptr_tag(v___x_502_) == 0)
{
lean_object* v_a_503_; lean_object* v_a_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v_a_503_ = lean_ctor_get(v___x_502_, 0);
lean_inc(v_a_503_);
v_a_504_ = lean_ctor_get(v___x_502_, 1);
lean_inc(v_a_504_);
lean_dec_ref_known(v___x_502_, 2);
v___x_505_ = lean_array_get_size(v_a_504_);
v___x_506_ = lean_nat_dec_lt(v___x_500_, v___x_505_);
if (v___x_506_ == 0)
{
lean_dec(v_a_504_);
v_a_494_ = v_a_503_;
goto v___jp_493_;
}
else
{
lean_object* v___x_507_; size_t v___x_508_; size_t v___x_509_; lean_object* v___y_510_; uint8_t v___y_511_; 
v___x_507_ = lean_box(0);
v___x_508_ = ((size_t)0ULL);
v___x_509_ = lean_usize_of_nat(v___x_505_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(v_a_504_, v___x_508_, v___x_509_, v___x_507_, v_a_489_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
lean_dec(v_a_504_);
if (v___y_511_ == 0)
{
lean_dec(v___y_510_);
v_a_494_ = v_a_503_;
goto v___jp_493_;
}
else
{
lean_dec(v_a_503_);
lean_dec_ref(v_leanOpts_491_);
lean_dec(v_toUpdate_488_);
struct lean_results_1 _res = {v___y_510_, v___y_511_};
return _res;
}
}
}
else
{
lean_object* v_a_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
lean_dec_ref(v_leanOpts_491_);
lean_dec(v_toUpdate_488_);
v_a_512_ = lean_ctor_get(v___x_502_, 1);
lean_inc(v_a_512_);
lean_dec_ref_known(v___x_502_, 2);
v___x_513_ = lean_array_get_size(v_a_512_);
v___x_514_ = lean_nat_dec_lt(v___x_500_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; uint8_t v_tag_516_; 
lean_dec(v_a_512_);
v___x_515_ = lean_box(0);
v_tag_516_ = 1;
struct lean_results_1 _res = {v___x_515_, v_tag_516_};
return _res;
}
else
{
lean_object* v___x_517_; size_t v___x_518_; size_t v___x_519_; lean_object* v___y_520_; uint8_t v___y_521_; 
v___x_517_ = lean_box(0);
v___x_518_ = ((size_t)0ULL);
v___x_519_ = lean_usize_of_nat(v___x_513_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_loadWorkspace_spec__0(v_a_512_, v___x_518_, v___x_519_, v___x_517_, v_a_489_);
v___y_520_ = _res.v0;
v___y_521_ = _res.v1;
}
lean_dec(v_a_512_);
if (v___y_521_ == 0)
{
uint8_t v_tag_522_; 
lean_dec(v___y_520_);
v_tag_522_ = 1;
struct lean_results_1 _res = {v___x_517_, v_tag_522_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_520_, v___y_521_};
return _res;
}
}
}
v___jp_493_:
{
lean_object* v___x_495_; lean_object* v___y_496_; uint8_t v___y_497_; 
v___x_495_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Workspace_updateAndMaterialize(v_a_494_, v_toUpdate_488_, v_leanOpts_491_, v_updateToolchain_492_, v_a_489_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
uint8_t v_tag_498_; 
lean_dec(v___y_496_);
v_tag_498_ = 0;
struct lean_results_1 _res = {v___x_495_, v_tag_498_};
return _res;
}
else
{
uint8_t v_tag_499_; 
v_tag_499_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_499_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_updateManifest___boxed(lean_object* v_config_523_, lean_object* v_toUpdate_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_Lake_updateManifest(v_config_523_, v_toUpdate_524_, v_a_525_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
lean_dec_ref(v_a_525_);
return v_res_527_;
}
}
lean_object* runtime_initialize_Lake_Load_Config(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Resolve(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Package(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Lean_Eval(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Toml(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_InitFacets(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Load_Workspace(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Toml(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_InitFacets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Load_Workspace(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Load_Config(uint8_t builtin);
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Load_Resolve(uint8_t builtin);
lean_object* initialize_Lake_Load_Package(uint8_t builtin);
lean_object* initialize_Lake_Load_Lean_Eval(uint8_t builtin);
lean_object* initialize_Lake_Load_Toml(uint8_t builtin);
lean_object* initialize_Lake_Build_InitFacets(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Load_Workspace(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Resolve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Lean_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Toml(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_InitFacets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Load_Workspace(builtin);
}
#ifdef __cplusplus
}
#endif
