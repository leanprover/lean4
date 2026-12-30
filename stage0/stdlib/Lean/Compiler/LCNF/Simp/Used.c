// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.Used
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM import Init.Omega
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_fvarId(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isUsed___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isUsed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_attachCodeDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_attachCodeDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(lean_object* v_fvarId_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_subst_5_; lean_object* v_used_6_; lean_object* v_binderRenaming_7_; lean_object* v_funDeclInfoMap_8_; uint8_t v_simplified_9_; lean_object* v_visited_10_; lean_object* v_inline_11_; lean_object* v_inlineLocal_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_23_; 
v___x_4_ = lean_st_ref_take(v_a_2_);
v_subst_5_ = lean_ctor_get(v___x_4_, 0);
v_used_6_ = lean_ctor_get(v___x_4_, 1);
v_binderRenaming_7_ = lean_ctor_get(v___x_4_, 2);
v_funDeclInfoMap_8_ = lean_ctor_get(v___x_4_, 3);
v_simplified_9_ = lean_ctor_get_uint8(v___x_4_, sizeof(void*)*7);
v_visited_10_ = lean_ctor_get(v___x_4_, 4);
v_inline_11_ = lean_ctor_get(v___x_4_, 5);
v_inlineLocal_12_ = lean_ctor_get(v___x_4_, 6);
v_isSharedCheck_23_ = !lean_is_exclusive(v___x_4_);
if (v_isSharedCheck_23_ == 0)
{
v___x_14_ = v___x_4_;
v_isShared_15_ = v_isSharedCheck_23_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_inlineLocal_12_);
lean_inc(v_inline_11_);
lean_inc(v_visited_10_);
lean_inc(v_funDeclInfoMap_8_);
lean_inc(v_binderRenaming_7_);
lean_inc(v_used_6_);
lean_inc(v_subst_5_);
lean_dec(v___x_4_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_23_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_19_; 
v___x_16_ = lean_box(0);
v___x_17_ = l_Lean_FVarIdSet_insert(v_used_6_, v_fvarId_1_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 1, v___x_17_);
v___x_19_ = v___x_14_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v_subst_5_);
lean_ctor_set(v_reuseFailAlloc_22_, 1, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_22_, 2, v_binderRenaming_7_);
lean_ctor_set(v_reuseFailAlloc_22_, 3, v_funDeclInfoMap_8_);
lean_ctor_set(v_reuseFailAlloc_22_, 4, v_visited_10_);
lean_ctor_set(v_reuseFailAlloc_22_, 5, v_inline_11_);
lean_ctor_set(v_reuseFailAlloc_22_, 6, v_inlineLocal_12_);
lean_ctor_set_uint8(v_reuseFailAlloc_22_, sizeof(void*)*7, v_simplified_9_);
v___x_19_ = v_reuseFailAlloc_22_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
lean_object* v___x_20_; uint8_t v_tag_21_; 
v___x_20_ = lean_st_ref_put(v_a_2_, v___x_19_);
v_tag_21_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_21_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg___boxed(lean_object* v_fvarId_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_24_, v_a_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v_a_25_);
return v_res_27_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFVar(lean_object* v_fvarId_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_28_, v_a_30_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFVar___boxed(lean_object* v_fvarId_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar(v_fvarId_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v_a_46_);
lean_dec_ref(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(lean_object* v_arg_49_, lean_object* v_a_50_){
_start:
{
if (lean_obj_tag(v_arg_49_) == 1)
{
lean_object* v_fvarId_52_; 
v_fvarId_52_ = lean_ctor_get(v_arg_49_, 0);
lean_inc(v_fvarId_52_);
lean_dec_ref_known(v_arg_49_, 1);
return l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_52_, v_a_50_);
}
else
{
lean_object* v___x_55_; uint8_t v_tag_56_; 
lean_dec(v_arg_49_);
v___x_55_ = lean_box(0);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___x_55_, v_tag_56_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg___boxed(lean_object* v_arg_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(v_arg_57_, v_a_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_58_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedArg(lean_object* v_arg_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(v_arg_61_, v_a_63_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedArg___boxed(lean_object* v_arg_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedArg(v_arg_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
lean_dec_ref(v_a_75_);
lean_dec(v_a_74_);
lean_dec_ref(v_a_73_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(lean_object* v_as_82_, size_t v_i_83_, size_t v_stop_84_, lean_object* v_b_85_, lean_object* v___y_86_){
_start:
{
uint8_t v___x_88_; 
v___x_88_ = lean_usize_dec_eq(v_i_83_, v_stop_84_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___y_90_; uint8_t v___y_91_; 
v___x_89_ = lean_array_uget_borrowed(v_as_82_, v_i_83_);
lean_inc(v___x_89_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedArg___redArg(v___x_89_, v___y_86_);
v___y_90_ = _res.v0;
v___y_91_ = _res.v1;
}
if (v___y_91_ == 0)
{
size_t v___x_92_; size_t v___x_93_; 
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_add(v_i_83_, v___x_92_);
v_i_83_ = v___x_93_;
v_b_85_ = v___y_90_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_90_, v___y_91_};
return _res;
}
}
else
{
uint8_t v_tag_96_; 
v_tag_96_ = 0;
struct lean_results_1 _res = {v_b_85_, v_tag_96_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg___boxed(lean_object* v_as_97_, lean_object* v_i_98_, lean_object* v_stop_99_, lean_object* v_b_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
size_t v_i_boxed_103_; size_t v_stop_boxed_104_; lean_object* v_res_105_; 
v_i_boxed_103_ = lean_unbox_usize(v_i_98_);
lean_dec(v_i_98_);
v_stop_boxed_104_ = lean_unbox_usize(v_stop_99_);
lean_dec(v_stop_99_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(v_as_97_, v_i_boxed_103_, v_stop_boxed_104_, v_b_100_, v___y_101_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_101_);
lean_dec_ref(v_as_97_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedLetValue(lean_object* v_e_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
switch(lean_obj_tag(v_e_106_))
{
case 2:
{
lean_object* v_struct_115_; 
v_struct_115_ = lean_ctor_get(v_e_106_, 2);
lean_inc(v_struct_115_);
lean_dec_ref_known(v_e_106_, 3);
return l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_struct_115_, v_a_108_);
}
case 3:
{
lean_object* v_args_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_args_118_ = lean_ctor_get(v_e_106_, 2);
lean_inc_ref(v_args_118_);
lean_dec_ref_known(v_e_106_, 3);
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_array_get_size(v_args_118_);
v___x_121_ = lean_box(0);
v___x_122_ = lean_nat_dec_lt(v___x_119_, v___x_120_);
if (v___x_122_ == 0)
{
uint8_t v_tag_123_; 
lean_dec_ref(v_args_118_);
v_tag_123_ = 0;
struct lean_results_1 _res = {v___x_121_, v_tag_123_};
return _res;
}
else
{
size_t v___x_124_; size_t v___x_125_; lean_object* v___y_126_; uint8_t v___y_127_; 
v___x_124_ = ((size_t)0ULL);
v___x_125_ = lean_usize_of_nat(v___x_120_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(v_args_118_, v___x_124_, v___x_125_, v___x_121_, v_a_108_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
lean_dec_ref(v_args_118_);
struct lean_results_1 _res = {v___y_126_, v___y_127_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_128_; lean_object* v_args_129_; lean_object* v___y_130_; uint8_t v___y_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v_fvarId_128_ = lean_ctor_get(v_e_106_, 0);
lean_inc(v_fvarId_128_);
v_args_129_ = lean_ctor_get(v_e_106_, 1);
lean_inc_ref(v_args_129_);
lean_dec_ref_known(v_e_106_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_128_, v_a_108_);
v___y_130_ = _res.v0;
v___y_131_ = _res.v1;
}
lean_dec(v___y_130_);
v___x_132_ = lean_unsigned_to_nat(0u);
v___x_133_ = lean_array_get_size(v_args_129_);
v___x_134_ = lean_box(0);
v___x_135_ = lean_nat_dec_lt(v___x_132_, v___x_133_);
if (v___x_135_ == 0)
{
uint8_t v_tag_136_; 
lean_dec_ref(v_args_129_);
v_tag_136_ = 0;
struct lean_results_1 _res = {v___x_134_, v_tag_136_};
return _res;
}
else
{
size_t v___x_137_; size_t v___x_138_; lean_object* v___y_139_; uint8_t v___y_140_; 
v___x_137_ = ((size_t)0ULL);
v___x_138_ = lean_usize_of_nat(v___x_133_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(v_args_129_, v___x_137_, v___x_138_, v___x_134_, v_a_108_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
lean_dec_ref(v_args_129_);
struct lean_results_1 _res = {v___y_139_, v___y_140_};
return _res;
}
}
default: 
{
lean_object* v___x_141_; uint8_t v_tag_142_; 
lean_dec(v_e_106_);
v___x_141_ = lean_box(0);
v_tag_142_ = 0;
struct lean_results_1 _res = {v___x_141_, v_tag_142_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedLetValue___boxed(lean_object* v_e_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedLetValue(v_e_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
return v_res_152_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0(lean_object* v_as_153_, size_t v_i_154_, size_t v_stop_155_, lean_object* v_b_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(v_as_153_, v_i_154_, v_stop_155_, v_b_156_, v___y_158_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___boxed(lean_object* v_as_167_, lean_object* v_i_168_, lean_object* v_stop_169_, lean_object* v_b_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
size_t v_i_boxed_179_; size_t v_stop_boxed_180_; lean_object* v_res_181_; 
v_i_boxed_179_ = lean_unbox_usize(v_i_168_);
lean_dec(v_i_168_);
v_stop_boxed_180_ = lean_unbox_usize(v_stop_169_);
lean_dec(v_stop_169_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0(v_as_167_, v_i_boxed_179_, v_stop_boxed_180_, v_b_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec_ref(v___y_173_);
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec_ref(v_as_167_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(lean_object* v_letDecl_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_value_191_; 
v_value_191_ = lean_ctor_get(v_letDecl_182_, 3);
lean_inc(v_value_191_);
lean_dec_ref(v_letDecl_182_);
return l_Lean_Compiler_LCNF_Simp_markUsedLetValue(v_value_191_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedLetDecl___boxed(lean_object* v_letDecl_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(v_letDecl_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0(lean_object* v_as_204_, size_t v_i_205_, size_t v_stop_206_, lean_object* v_b_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v___y_217_; uint8_t v___x_224_; 
v___x_224_ = lean_usize_dec_eq(v_i_205_, v_stop_206_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; 
v___x_225_ = lean_array_uget_borrowed(v_as_204_, v_i_205_);
switch(lean_obj_tag(v___x_225_))
{
case 0:
{
lean_object* v_code_226_; 
v_code_226_ = lean_ctor_get(v___x_225_, 2);
lean_inc_ref(v_code_226_);
v___y_217_ = v_code_226_;
goto v___jp_216_;
}
case 1:
{
lean_object* v_code_227_; 
v_code_227_ = lean_ctor_get(v___x_225_, 1);
lean_inc_ref(v_code_227_);
v___y_217_ = v_code_227_;
goto v___jp_216_;
}
case 2:
{
lean_object* v_code_228_; 
v_code_228_ = lean_ctor_get(v___x_225_, 0);
lean_inc_ref(v_code_228_);
v___y_217_ = v_code_228_;
goto v___jp_216_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_229_; 
v_tag_229_ = 0;
struct lean_results_1 _res = {v_b_207_, v_tag_229_};
return _res;
}
v___jp_216_:
{
lean_object* v___y_218_; uint8_t v___y_219_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedCode(v___y_217_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
size_t v___x_220_; size_t v___x_221_; 
v___x_220_ = ((size_t)1ULL);
v___x_221_ = lean_usize_add(v_i_205_, v___x_220_);
v_i_205_ = v___x_221_;
v_b_207_ = v___y_218_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_218_, v___y_219_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedCode(lean_object* v_code_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_decl_240_; lean_object* v_k_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; 
switch(lean_ptr_tag(v_code_230_))
{
case 0:
{
lean_object* v_decl_253_; lean_object* v_k_254_; lean_object* v___y_255_; uint8_t v___y_256_; 
v_decl_253_ = lean_ctor_get(v_code_230_, 0);
lean_inc_ref(v_decl_253_);
v_k_254_ = lean_ctor_get(v_code_230_, 1);
lean_inc_ref(v_k_254_);
lean_dec_ref_known(v_code_230_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(v_decl_253_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
if (v___y_256_ == 0)
{
lean_dec(v___y_255_);
v_code_230_ = v_k_254_;
goto _start;
}
else
{
lean_dec_ref(v_k_254_);
struct lean_results_1 _res = {v___y_255_, v___y_256_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_259_; lean_object* v_args_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v_fvarId_259_ = lean_ctor_get(v_code_230_, 0);
lean_inc(v_fvarId_259_);
v_args_260_ = lean_ctor_get(v_code_230_, 1);
lean_inc_ref(v_args_260_);
lean_dec_ref_known(v_code_230_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_259_, v_a_232_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
lean_dec(v___y_261_);
v___x_263_ = lean_unsigned_to_nat(0u);
v___x_264_ = lean_array_get_size(v_args_260_);
v___x_265_ = lean_box(0);
v___x_266_ = lean_nat_dec_lt(v___x_263_, v___x_264_);
if (v___x_266_ == 0)
{
uint8_t v_tag_267_; 
lean_dec_ref(v_args_260_);
v_tag_267_ = 0;
struct lean_results_1 _res = {v___x_265_, v_tag_267_};
return _res;
}
else
{
size_t v___x_268_; size_t v___x_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v___x_268_ = ((size_t)0ULL);
v___x_269_ = lean_usize_of_nat(v___x_264_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedLetValue_spec__0___redArg(v_args_260_, v___x_268_, v___x_269_, v___x_265_, v_a_232_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
lean_dec_ref(v_args_260_);
struct lean_results_1 _res = {v___y_270_, v___y_271_};
return _res;
}
}
else
{
lean_dec_ref(v_args_260_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
case 4:
{
lean_object* v_cases_272_; lean_object* v_discr_273_; lean_object* v_alts_274_; lean_object* v___y_275_; uint8_t v___y_276_; 
v_cases_272_ = lean_ctor_get(v_code_230_, 0);
lean_inc_ref(v_cases_272_);
lean_dec_ref_known(v_code_230_, 1);
v_discr_273_ = lean_ctor_get(v_cases_272_, 2);
lean_inc(v_discr_273_);
v_alts_274_ = lean_ctor_get(v_cases_272_, 3);
lean_inc_ref(v_alts_274_);
lean_dec_ref(v_cases_272_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_discr_273_, v_a_232_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
lean_dec(v___y_275_);
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_array_get_size(v_alts_274_);
v___x_279_ = lean_box(0);
v___x_280_ = lean_nat_dec_lt(v___x_277_, v___x_278_);
if (v___x_280_ == 0)
{
uint8_t v_tag_281_; 
lean_dec_ref(v_alts_274_);
v_tag_281_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_281_};
return _res;
}
else
{
size_t v___x_282_; size_t v___x_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
v___x_282_ = ((size_t)0ULL);
v___x_283_ = lean_usize_of_nat(v___x_278_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0(v_alts_274_, v___x_282_, v___x_283_, v___x_279_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
lean_dec_ref(v_alts_274_);
struct lean_results_1 _res = {v___y_284_, v___y_285_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_274_);
struct lean_results_1 _res = {v___y_275_, v___y_276_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_286_; 
v_fvarId_286_ = lean_ctor_get(v_code_230_, 0);
lean_inc(v_fvarId_286_);
lean_dec_ref_known(v_code_230_, 1);
return l_Lean_Compiler_LCNF_Simp_markUsedFVar___redArg(v_fvarId_286_, v_a_232_);
}
case 6:
{
lean_object* v___x_289_; uint8_t v_tag_290_; 
lean_dec_ref_known(v_code_230_, 1);
v___x_289_ = lean_box(0);
v_tag_290_ = 0;
struct lean_results_1 _res = {v___x_289_, v_tag_290_};
return _res;
}
default: 
{
lean_object* v_decl_291_; lean_object* v_k_292_; 
v_decl_291_ = lean_ctor_get(v_code_230_, 0);
lean_inc_ref(v_decl_291_);
v_k_292_ = lean_ctor_get(v_code_230_, 1);
lean_inc_ref(v_k_292_);
lean_dec_ref(v_code_230_);
v_decl_240_ = v_decl_291_;
v_k_241_ = v_k_292_;
v___y_242_ = v_a_231_;
v___y_243_ = v_a_232_;
v___y_244_ = v_a_233_;
v___y_245_ = v_a_234_;
v___y_246_ = v_a_235_;
v___y_247_ = v_a_236_;
v___y_248_ = v_a_237_;
goto v___jp_239_;
}
}
v___jp_239_:
{
lean_object* v___y_249_; uint8_t v___y_250_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_decl_240_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_dec(v___y_249_);
v_code_230_ = v_k_241_;
v_a_231_ = v___y_242_;
v_a_232_ = v___y_243_;
v_a_233_ = v___y_244_;
v_a_234_ = v___y_245_;
v_a_235_ = v___y_246_;
v_a_236_ = v___y_247_;
v_a_237_ = v___y_248_;
goto _start;
}
else
{
lean_dec_ref(v_k_241_);
struct lean_results_1 _res = {v___y_249_, v___y_250_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(lean_object* v_funDecl_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_value_302_; 
v_value_302_ = lean_ctor_get(v_funDecl_293_, 4);
lean_inc_ref(v_value_302_);
lean_dec_ref(v_funDecl_293_);
return l_Lean_Compiler_LCNF_Simp_markUsedCode(v_value_302_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedFunDecl___boxed(lean_object* v_funDecl_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_funDecl_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0___boxed(lean_object* v_as_315_, lean_object* v_i_316_, lean_object* v_stop_317_, lean_object* v_b_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
size_t v_i_boxed_327_; size_t v_stop_boxed_328_; lean_object* v_res_329_; 
v_i_boxed_327_ = lean_unbox_usize(v_i_316_);
lean_dec(v_i_316_);
v_stop_boxed_328_ = lean_unbox_usize(v_stop_317_);
lean_dec(v_stop_317_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_markUsedCode_spec__0(v_as_315_, v_i_boxed_327_, v_stop_boxed_328_, v_b_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec_ref(v_as_315_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markUsedCode___boxed(lean_object* v_code_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedCode(v_code_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
return v_res_339_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg(lean_object* v_k_340_, lean_object* v_t_341_){
_start:
{
if (!lean_is_scalar(v_t_341_))
{
lean_object* v_k_342_; lean_object* v_l_343_; lean_object* v_r_344_; uint8_t v___x_345_; 
v_k_342_ = lean_ctor_get(v_t_341_, 1);
v_l_343_ = lean_ctor_get(v_t_341_, 3);
v_r_344_ = lean_ctor_get(v_t_341_, 4);
v___x_345_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_340_, v_k_342_);
switch(v___x_345_)
{
case 0:
{
v_t_341_ = v_l_343_;
goto _start;
}
case 1:
{
uint8_t v___x_347_; 
v___x_347_ = 1;
return v___x_347_;
}
case 2:
{
v_t_341_ = v_r_344_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_349_; 
v___x_349_ = 0;
return v___x_349_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg___boxed(lean_object* v_k_350_, lean_object* v_t_351_){
_start:
{
uint8_t v_res_352_; lean_object* v_r_353_; 
v_res_352_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg(v_k_350_, v_t_351_);
lean_dec(v_t_351_);
lean_dec(v_k_350_);
v_r_353_ = lean_box(v_res_352_);
return v_r_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed___redArg(lean_object* v_fvarId_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___x_357_; lean_object* v_used_358_; uint8_t v___x_359_; uint8_t v_tag_360_; lean_object* v___x_361_; 
v___x_357_ = lean_st_ref_get(v_a_355_);
v_used_358_ = lean_ctor_get(v___x_357_, 1);
lean_inc(v_used_358_);
lean_dec(v___x_357_);
v___x_359_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg(v_fvarId_354_, v_used_358_);
lean_dec(v_used_358_);
v_tag_360_ = 0;
v___x_361_ = lean_box(v___x_359_);
struct lean_results_1 _res = {v___x_361_, v_tag_360_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isUsed___redArg___boxed(lean_object* v_fvarId_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_362_, v_a_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v_a_363_);
lean_dec(v_fvarId_362_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed(lean_object* v_fvarId_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_366_, v_a_368_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isUsed___boxed(lean_object* v_fvarId_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed(v_fvarId_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
lean_dec(v_a_382_);
lean_dec_ref(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_fvarId_377_);
return v_res_386_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0(lean_object* v_00_u03b2_387_, lean_object* v_k_388_, lean_object* v_t_389_){
_start:
{
uint8_t v___x_390_; 
v___x_390_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___redArg(v_k_388_, v_t_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0___boxed(lean_object* v_00_u03b2_391_, lean_object* v_k_392_, lean_object* v_t_393_){
_start:
{
uint8_t v_res_394_; lean_object* v_r_395_; 
v_res_394_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Simp_isUsed_spec__0(v_00_u03b2_391_, v_k_392_, v_t_393_);
lean_dec(v_t_393_);
lean_dec(v_k_392_);
v_r_395_ = lean_box(v_res_394_);
return v_r_395_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0(void){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
return v___x_396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go(lean_object* v_decls_397_, lean_object* v_i_398_, lean_object* v_code_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v___x_409_ = lean_nat_dec_lt(v___x_408_, v_i_398_);
if (v___x_409_ == 0)
{
uint8_t v_tag_410_; 
lean_dec(v_i_398_);
v_tag_410_ = 0;
struct lean_results_1 _res = {v_code_399_, v_tag_410_};
return _res;
}
else
{
uint8_t v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v_decl_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; uint8_t v___x_419_; 
v___x_411_ = 0;
v___x_412_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0, &l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___closed__0);
v___x_413_ = lean_unsigned_to_nat(1u);
v___x_414_ = lean_nat_sub(v_i_398_, v___x_413_);
lean_dec(v_i_398_);
v_decl_415_ = lean_array_get_borrowed(v___x_412_, v_decls_397_, v___x_414_);
v___x_416_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_decl_415_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v___x_416_, v_a_401_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
lean_dec(v___x_416_);
v___x_419_ = lean_unbox(v___y_417_);
lean_dec(v___y_417_);
if (v___x_419_ == 0)
{
lean_object* v___y_420_; uint8_t v___y_421_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v___x_411_, v_decl_415_, v_a_404_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
lean_dec(v___y_420_);
v_i_398_ = v___x_414_;
goto _start;
}
else
{
uint8_t v_tag_424_; 
lean_dec(v___x_414_);
lean_dec_ref(v_code_399_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_424_};
return _res;
}
}
else
{
switch(lean_obj_tag(v_decl_415_))
{
case 0:
{
lean_object* v_decl_425_; lean_object* v___y_426_; uint8_t v___y_427_; 
v_decl_425_ = lean_ctor_get(v_decl_415_, 0);
lean_inc_ref(v_decl_425_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedLetDecl(v_decl_425_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
lean_object* v___x_428_; 
lean_dec(v___y_426_);
lean_inc_ref(v_decl_425_);
v___x_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_428_, 0, v_decl_425_);
lean_ctor_set(v___x_428_, 1, v_code_399_);
v_i_398_ = v___x_414_;
v_code_399_ = v___x_428_;
goto _start;
}
else
{
uint8_t v_tag_431_; 
lean_dec(v___x_414_);
lean_dec_ref(v_code_399_);
v_tag_431_ = 1;
struct lean_results_1 _res = {v___y_426_, v_tag_431_};
return _res;
}
}
case 1:
{
lean_object* v_decl_432_; lean_object* v___y_433_; uint8_t v___y_434_; 
v_decl_432_ = lean_ctor_get(v_decl_415_, 0);
lean_inc_ref(v_decl_432_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_decl_432_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v___x_435_; 
lean_dec(v___y_433_);
lean_inc_ref(v_decl_432_);
v___x_435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_435_, 0, v_decl_432_);
lean_ctor_set(v___x_435_, 1, v_code_399_);
v_i_398_ = v___x_414_;
v_code_399_ = v___x_435_;
goto _start;
}
else
{
uint8_t v_tag_438_; 
lean_dec(v___x_414_);
lean_dec_ref(v_code_399_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_438_};
return _res;
}
}
case 2:
{
lean_object* v_decl_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v_decl_439_ = lean_ctor_get(v_decl_415_, 0);
lean_inc_ref(v_decl_439_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markUsedFunDecl(v_decl_439_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_object* v___x_442_; 
lean_dec(v___y_440_);
lean_inc_ref(v_decl_439_);
v___x_442_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_442_, 0, v_decl_439_);
lean_ctor_set(v___x_442_, 1, v_code_399_);
v_i_398_ = v___x_414_;
v_code_399_ = v___x_442_;
goto _start;
}
else
{
uint8_t v_tag_445_; 
lean_dec(v___x_414_);
lean_dec_ref(v_code_399_);
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_445_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go___boxed(lean_object* v_decls_446_, lean_object* v_i_447_, lean_object* v_code_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go(v_decls_446_, v_i_447_, v_code_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec_ref(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec_ref(v_decls_446_);
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_attachCodeDecls(lean_object* v_decls_458_, lean_object* v_code_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = lean_array_get_size(v_decls_458_);
return l___private_Lean_Compiler_LCNF_Simp_Used_0__Lean_Compiler_LCNF_Simp_attachCodeDecls_go(v_decls_458_, v___x_468_, v_code_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_attachCodeDecls___boxed(lean_object* v_decls_471_, lean_object* v_code_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_attachCodeDecls(v_decls_471_, v_code_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec_ref(v_decls_471_);
return v_res_481_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
}
#ifdef __cplusplus
}
#endif
