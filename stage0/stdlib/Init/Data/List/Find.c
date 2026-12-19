// Lean compiler output
// Module: Init.Data.List.Find
// Imports: import all Init.Data.List.Attach public import Init.Data.List.Attach import Init.Data.Fin.Lemmas import Init.Data.List.Impl import Init.Data.List.Range import Init.Data.List.Sublist import Init.Data.List.TakeDrop import Init.Data.Nat.Lemmas import Init.Data.Prod import Init.Omega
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findSome_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findSome_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_getLast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_getLast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findIdx_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findIdx_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findSome_x3f_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v___x_4_; lean_object* v___x_5_; 
lean_dec(v_h__1_2_);
v___x_4_ = lean_box(0);
v___x_5_ = lean_apply_1(v_h__2_3_, v___x_4_);
return v___x_5_;
}
else
{
lean_object* v_val_6_; lean_object* v___x_7_; 
lean_dec(v_h__2_3_);
v_val_6_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_val_6_);
lean_dec_ref_known(v_x_1_, 1);
v___x_7_ = lean_apply_1(v_h__1_2_, v_val_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findSome_x3f_match__1_splitter(lean_object* v_00_u03b2_8_, lean_object* v_motive_9_, lean_object* v_x_10_, lean_object* v_h__1_11_, lean_object* v_h__2_12_){
_start:
{
if (lean_obj_tag(v_x_10_) == 0)
{
lean_object* v___x_13_; lean_object* v___x_14_; 
lean_dec(v_h__1_11_);
v___x_13_ = lean_box(0);
v___x_14_ = lean_apply_1(v_h__2_12_, v___x_13_);
return v___x_14_;
}
else
{
lean_object* v_val_15_; lean_object* v___x_16_; 
lean_dec(v_h__2_12_);
v_val_15_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_val_15_);
lean_dec_ref_known(v_x_10_, 1);
v___x_16_ = lean_apply_1(v_h__1_11_, v_val_15_);
return v___x_16_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_getLast_x3f_match__1_splitter___redArg(lean_object* v_x_17_, lean_object* v_h__1_18_, lean_object* v_h__2_19_){
_start:
{
if (lean_obj_tag(v_x_17_) == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; 
lean_dec(v_h__2_19_);
v___x_20_ = lean_box(0);
v___x_21_ = lean_apply_1(v_h__1_18_, v___x_20_);
return v___x_21_;
}
else
{
lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v___x_24_; 
lean_dec(v_h__1_18_);
v_head_22_ = lean_ctor_get(v_x_17_, 0);
lean_inc(v_head_22_);
v_tail_23_ = lean_ctor_get(v_x_17_, 1);
lean_inc(v_tail_23_);
lean_dec_ref_known(v_x_17_, 2);
v___x_24_ = lean_apply_2(v_h__2_19_, v_head_22_, v_tail_23_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_getLast_x3f_match__1_splitter(lean_object* v_00_u03b1_25_, lean_object* v_motive_26_, lean_object* v_x_27_, lean_object* v_h__1_28_, lean_object* v_h__2_29_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v_h__2_29_);
v___x_30_ = lean_box(0);
v___x_31_ = lean_apply_1(v_h__1_28_, v___x_30_);
return v___x_31_;
}
else
{
lean_object* v_head_32_; lean_object* v_tail_33_; lean_object* v___x_34_; 
lean_dec(v_h__1_28_);
v_head_32_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_head_32_);
v_tail_33_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_tail_33_);
lean_dec_ref_known(v_x_27_, 2);
v___x_34_ = lean_apply_2(v_h__2_29_, v_head_32_, v_tail_33_);
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filterMap_match__1_splitter___redArg(lean_object* v_x_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_){
_start:
{
if (lean_obj_tag(v_x_35_) == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_h__2_37_);
v___x_38_ = lean_box(0);
v___x_39_ = lean_apply_1(v_h__1_36_, v___x_38_);
return v___x_39_;
}
else
{
lean_object* v_val_40_; lean_object* v___x_41_; 
lean_dec(v_h__1_36_);
v_val_40_ = lean_ctor_get(v_x_35_, 0);
lean_inc(v_val_40_);
lean_dec_ref_known(v_x_35_, 1);
v___x_41_ = lean_apply_1(v_h__2_37_, v_val_40_);
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filterMap_match__1_splitter(lean_object* v_00_u03b2_42_, lean_object* v_motive_43_, lean_object* v_x_44_, lean_object* v_h__1_45_, lean_object* v_h__2_46_){
_start:
{
if (lean_obj_tag(v_x_44_) == 0)
{
lean_object* v___x_47_; lean_object* v___x_48_; 
lean_dec(v_h__2_46_);
v___x_47_ = lean_box(0);
v___x_48_ = lean_apply_1(v_h__1_45_, v___x_47_);
return v___x_48_;
}
else
{
lean_object* v_val_49_; lean_object* v___x_50_; 
lean_dec(v_h__1_45_);
v_val_49_ = lean_ctor_get(v_x_44_, 0);
lean_inc(v_val_49_);
lean_dec_ref_known(v_x_44_, 1);
v___x_50_ = lean_apply_1(v_h__2_46_, v_val_49_);
return v___x_50_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___redArg(uint8_t v_x_51_, lean_object* v_h__1_52_, lean_object* v_h__2_53_){
_start:
{
if (v_x_51_ == 0)
{
lean_object* v___x_54_; lean_object* v___x_55_; 
lean_dec(v_h__1_52_);
v___x_54_ = lean_box(0);
v___x_55_ = lean_apply_1(v_h__2_53_, v___x_54_);
return v___x_55_;
}
else
{
lean_object* v___x_56_; lean_object* v___x_57_; 
lean_dec(v_h__2_53_);
v___x_56_ = lean_box(0);
v___x_57_ = lean_apply_1(v_h__1_52_, v___x_56_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___redArg___boxed(lean_object* v_x_58_, lean_object* v_h__1_59_, lean_object* v_h__2_60_){
_start:
{
uint8_t v_x_24__boxed_61_; lean_object* v_res_62_; 
v_x_24__boxed_61_ = lean_unbox(v_x_58_);
v_res_62_ = l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___redArg(v_x_24__boxed_61_, v_h__1_59_, v_h__2_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter(lean_object* v_motive_63_, uint8_t v_x_64_, lean_object* v_h__1_65_, lean_object* v_h__2_66_){
_start:
{
if (v_x_64_ == 0)
{
lean_object* v___x_67_; lean_object* v___x_68_; 
lean_dec(v_h__1_65_);
v___x_67_ = lean_box(0);
v___x_68_ = lean_apply_1(v_h__2_66_, v___x_67_);
return v___x_68_;
}
else
{
lean_object* v___x_69_; lean_object* v___x_70_; 
lean_dec(v_h__2_66_);
v___x_69_ = lean_box(0);
v___x_70_ = lean_apply_1(v_h__1_65_, v___x_69_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_filter_match__1_splitter___boxed(lean_object* v_motive_71_, lean_object* v_x_72_, lean_object* v_h__1_73_, lean_object* v_h__2_74_){
_start:
{
uint8_t v_x_35__boxed_75_; lean_object* v_res_76_; 
v_x_35__boxed_75_ = lean_unbox(v_x_72_);
v_res_76_ = l___private_Init_Data_List_Find_0__List_filter_match__1_splitter(v_motive_71_, v_x_35__boxed_75_, v_h__1_73_, v_h__2_74_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findIdx_go_match__1_splitter___redArg(lean_object* v_x_77_, lean_object* v_x_78_, lean_object* v_h__1_79_, lean_object* v_h__2_80_){
_start:
{
if (lean_obj_tag(v_x_77_) == 0)
{
lean_object* v___x_81_; 
lean_dec(v_h__2_80_);
v___x_81_ = lean_apply_1(v_h__1_79_, v_x_78_);
return v___x_81_;
}
else
{
lean_object* v_head_82_; lean_object* v_tail_83_; lean_object* v___x_84_; 
lean_dec(v_h__1_79_);
v_head_82_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_head_82_);
v_tail_83_ = lean_ctor_get(v_x_77_, 1);
lean_inc(v_tail_83_);
lean_dec_ref_known(v_x_77_, 2);
v___x_84_ = lean_apply_3(v_h__2_80_, v_head_82_, v_tail_83_, v_x_78_);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findIdx_go_match__1_splitter(lean_object* v_00_u03b1_85_, lean_object* v_motive_86_, lean_object* v_x_87_, lean_object* v_x_88_, lean_object* v_h__1_89_, lean_object* v_h__2_90_){
_start:
{
if (lean_obj_tag(v_x_87_) == 0)
{
lean_object* v___x_91_; 
lean_dec(v_h__2_90_);
v___x_91_ = lean_apply_1(v_h__1_89_, v_x_88_);
return v___x_91_;
}
else
{
lean_object* v_head_92_; lean_object* v_tail_93_; lean_object* v___x_94_; 
lean_dec(v_h__1_89_);
v_head_92_ = lean_ctor_get(v_x_87_, 0);
lean_inc(v_head_92_);
v_tail_93_ = lean_ctor_get(v_x_87_, 1);
lean_inc(v_tail_93_);
lean_dec_ref_known(v_x_87_, 2);
v___x_94_ = lean_apply_3(v_h__2_90_, v_head_92_, v_tail_93_, v_x_88_);
return v___x_94_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter___redArg(lean_object* v_x_95_, lean_object* v_x_96_, lean_object* v_h__1_97_, lean_object* v_h__2_98_){
_start:
{
if (lean_obj_tag(v_x_95_) == 0)
{
lean_object* v___x_99_; 
lean_dec(v_h__2_98_);
v___x_99_ = lean_apply_2(v_h__1_97_, v_x_96_, lean_box(0));
return v___x_99_;
}
else
{
lean_object* v_head_100_; lean_object* v_tail_101_; lean_object* v___x_102_; 
lean_dec(v_h__1_97_);
v_head_100_ = lean_ctor_get(v_x_95_, 0);
lean_inc(v_head_100_);
v_tail_101_ = lean_ctor_get(v_x_95_, 1);
lean_inc(v_tail_101_);
lean_dec_ref_known(v_x_95_, 2);
v___x_102_ = lean_apply_4(v_h__2_98_, v_head_100_, v_tail_101_, v_x_96_, lean_box(0));
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter(lean_object* v_00_u03b1_103_, lean_object* v_l_104_, lean_object* v_motive_105_, lean_object* v_x_106_, lean_object* v_x_107_, lean_object* v_x_108_, lean_object* v_h__1_109_, lean_object* v_h__2_110_){
_start:
{
if (lean_obj_tag(v_x_106_) == 0)
{
lean_object* v___x_111_; 
lean_dec(v_h__2_110_);
v___x_111_ = lean_apply_2(v_h__1_109_, v_x_107_, lean_box(0));
return v___x_111_;
}
else
{
lean_object* v_head_112_; lean_object* v_tail_113_; lean_object* v___x_114_; 
lean_dec(v_h__1_109_);
v_head_112_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_head_112_);
v_tail_113_ = lean_ctor_get(v_x_106_, 1);
lean_inc(v_tail_113_);
lean_dec_ref_known(v_x_106_, 2);
v___x_114_ = lean_apply_4(v_h__2_110_, v_head_112_, v_tail_113_, v_x_107_, lean_box(0));
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter___boxed(lean_object* v_00_u03b1_115_, lean_object* v_l_116_, lean_object* v_motive_117_, lean_object* v_x_118_, lean_object* v_x_119_, lean_object* v_x_120_, lean_object* v_h__1_121_, lean_object* v_h__2_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l___private_Init_Data_List_Find_0__List_findFinIdx_x3f_go_match__1_splitter(v_00_u03b1_115_, v_l_116_, v_motive_117_, v_x_118_, v_x_119_, v_x_120_, v_h__1_121_, v_h__2_122_);
lean_dec(v_l_116_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter___redArg(lean_object* v_o_124_, lean_object* v_h__1_125_, lean_object* v_h__2_126_){
_start:
{
if (lean_obj_tag(v_o_124_) == 0)
{
lean_object* v___x_127_; 
lean_dec(v_h__2_126_);
v___x_127_ = lean_apply_1(v_h__1_125_, lean_box(0));
return v___x_127_;
}
else
{
lean_object* v_val_128_; lean_object* v___x_129_; 
lean_dec(v_h__1_125_);
v_val_128_ = lean_ctor_get(v_o_124_, 0);
lean_inc(v_val_128_);
lean_dec_ref_known(v_o_124_, 1);
v___x_129_ = lean_apply_2(v_h__2_126_, v_val_128_, lean_box(0));
return v___x_129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter(lean_object* v_00_u03b1_130_, lean_object* v_p_131_, lean_object* v_o_x27_132_, lean_object* v_motive_133_, lean_object* v_o_134_, lean_object* v_h_135_, lean_object* v_h__1_136_, lean_object* v_h__2_137_){
_start:
{
if (lean_obj_tag(v_o_134_) == 0)
{
lean_object* v___x_138_; 
lean_dec(v_h__2_137_);
v___x_138_ = lean_apply_1(v_h__1_136_, lean_box(0));
return v___x_138_;
}
else
{
lean_object* v_val_139_; lean_object* v___x_140_; 
lean_dec(v_h__1_136_);
v_val_139_ = lean_ctor_get(v_o_134_, 0);
lean_inc(v_val_139_);
lean_dec_ref_known(v_o_134_, 1);
v___x_140_ = lean_apply_2(v_h__2_137_, v_val_139_, lean_box(0));
return v___x_140_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter___boxed(lean_object* v_00_u03b1_141_, lean_object* v_p_142_, lean_object* v_o_x27_143_, lean_object* v_motive_144_, lean_object* v_o_145_, lean_object* v_h_146_, lean_object* v_h__1_147_, lean_object* v_h__2_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l___private_Init_Data_List_Find_0__Option_pmap__or_match__1_splitter(v_00_u03b1_141_, v_p_142_, v_o_x27_143_, v_motive_144_, v_o_145_, v_h_146_, v_h__1_147_, v_h__2_148_);
lean_dec(v_o_x27_143_);
return v_res_149_;
}
}
lean_object* runtime_initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Fin_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Prod(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Find(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Fin_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Prod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Find(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* initialize_Init_Data_Fin_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* initialize_Init_Data_List_Range(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Prod(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Find(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Fin_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Prod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Find(builtin);
}
#ifdef __cplusplus
}
#endif
