// Lean compiler output
// Module: Init.Data.Vector.Lemmas
// Imports: import all Init.Data.Array.Basic public import Init.Data.Vector.Basic import all Init.Data.Vector.Basic public import Init.Data.List.MapIdx import Init.ByCases import Init.Data.Array.Bootstrap import Init.Data.Array.Count import Init.Data.Array.Find import Init.Data.Array.OfFn import Init.Data.Bool import Init.Data.Fin.Lemmas import Init.Data.List.TakeDrop import Init.Data.Nat.Simproc import Init.TacticsExtra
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_log2(lean_object*);
uint8_t l_Nat_allLTTR_split___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Nat_anyLTTR_split___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Array_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsAndMemOfDecidablePred(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsAndMemOfDecidablePred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableMemOfLawfulBEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableMemOfLawfulBEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableMemOfLawfulBEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Vector_instDecidableMemOfLawfulBEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorZero___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorZero___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorZero(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorZero___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorSucc___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorSucc___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorSucc(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorSucc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorZero___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorZero___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorZero(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorZero___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorSucc___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorSucc___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorSucc(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorSucc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0(lean_object* v_xs_1_, lean_object* v_inst_2_, lean_object* v_i_3_, lean_object* v_h_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_5_ = lean_array_fget_borrowed(v_xs_1_, v_i_3_);
lean_inc(v___x_5_);
v___x_6_ = lean_apply_1(v_inst_2_, v___x_5_);
v___x_7_ = lean_unbox(v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0___boxed(lean_object* v_xs_8_, lean_object* v_inst_9_, lean_object* v_i_10_, lean_object* v_h_11_){
_start:
{
uint8_t v_res_12_; lean_object* v_r_13_; 
v_res_12_ = l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0(v_xs_8_, v_inst_9_, v_i_10_, v_h_11_);
lean_dec(v_i_10_);
lean_dec_ref(v_xs_8_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred___redArg(lean_object* v_n_14_, lean_object* v_xs_15_, lean_object* v_inst_16_){
_start:
{
lean_object* v___f_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v___f_17_ = lean_alloc_closure((void*)(l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_17_, 0, v_xs_15_);
lean_closure_set(v___f_17_, 1, v_inst_16_);
v___x_18_ = lean_nat_log2(v_n_14_);
v___x_19_ = lean_unsigned_to_nat(0u);
v___x_20_ = l_Nat_allLTTR_split___redArg(v___f_17_, v___x_18_, v_n_14_, v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___boxed(lean_object* v_n_21_, lean_object* v_xs_22_, lean_object* v_inst_23_){
_start:
{
uint8_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = l_Vector_instDecidableForallForallMemOfDecidablePred___redArg(v_n_21_, v_xs_22_, v_inst_23_);
v_r_25_ = lean_box(v_res_24_);
return v_r_25_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallForallMemOfDecidablePred(lean_object* v_00_u03b1_26_, lean_object* v_n_27_, lean_object* v_xs_28_, lean_object* v_p_29_, lean_object* v_inst_30_){
_start:
{
uint8_t v___x_31_; 
v___x_31_ = l_Vector_instDecidableForallForallMemOfDecidablePred___redArg(v_n_27_, v_xs_28_, v_inst_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallForallMemOfDecidablePred___boxed(lean_object* v_00_u03b1_32_, lean_object* v_n_33_, lean_object* v_xs_34_, lean_object* v_p_35_, lean_object* v_inst_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Vector_instDecidableForallForallMemOfDecidablePred(v_00_u03b1_32_, v_n_33_, v_xs_34_, v_p_35_, v_inst_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg(lean_object* v_n_39_, lean_object* v_xs_40_, lean_object* v_inst_41_){
_start:
{
lean_object* v___f_42_; lean_object* v___x_43_; lean_object* v___x_44_; uint8_t v___x_45_; 
v___f_42_ = lean_alloc_closure((void*)(l_Vector_instDecidableForallForallMemOfDecidablePred___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_42_, 0, v_xs_40_);
lean_closure_set(v___f_42_, 1, v_inst_41_);
v___x_43_ = lean_nat_log2(v_n_39_);
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = l_Nat_anyLTTR_split___redArg(v___f_42_, v___x_43_, v_n_39_, v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg___boxed(lean_object* v_n_46_, lean_object* v_xs_47_, lean_object* v_inst_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg(v_n_46_, v_xs_47_, v_inst_48_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsAndMemOfDecidablePred(lean_object* v_00_u03b1_51_, lean_object* v_n_52_, lean_object* v_xs_53_, lean_object* v_p_54_, lean_object* v_inst_55_){
_start:
{
uint8_t v___x_56_; 
v___x_56_ = l_Vector_instDecidableExistsAndMemOfDecidablePred___redArg(v_n_52_, v_xs_53_, v_inst_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsAndMemOfDecidablePred___boxed(lean_object* v_00_u03b1_57_, lean_object* v_n_58_, lean_object* v_xs_59_, lean_object* v_p_60_, lean_object* v_inst_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = l_Vector_instDecidableExistsAndMemOfDecidablePred(v_00_u03b1_57_, v_n_58_, v_xs_59_, v_p_60_, v_inst_61_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableMemOfLawfulBEq___redArg(lean_object* v_inst_64_, lean_object* v_a_65_, lean_object* v_as_66_){
_start:
{
uint8_t v___x_67_; 
v___x_67_ = l_Array_contains___redArg(v_inst_64_, v_as_66_, v_a_65_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableMemOfLawfulBEq___redArg___boxed(lean_object* v_inst_68_, lean_object* v_a_69_, lean_object* v_as_70_){
_start:
{
uint8_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l_Vector_instDecidableMemOfLawfulBEq___redArg(v_inst_68_, v_a_69_, v_as_70_);
v_r_72_ = lean_box(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableMemOfLawfulBEq(lean_object* v_00_u03b1_73_, lean_object* v_n_74_, lean_object* v_inst_75_, lean_object* v_inst_76_, lean_object* v_a_77_, lean_object* v_as_78_){
_start:
{
uint8_t v___x_79_; 
v___x_79_ = l_Array_contains___redArg(v_inst_75_, v_as_78_, v_a_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableMemOfLawfulBEq___boxed(lean_object* v_00_u03b1_80_, lean_object* v_n_81_, lean_object* v_inst_82_, lean_object* v_inst_83_, lean_object* v_a_84_, lean_object* v_as_85_){
_start:
{
uint8_t v_res_86_; lean_object* v_r_87_; 
v_res_86_ = l_Vector_instDecidableMemOfLawfulBEq(v_00_u03b1_80_, v_n_81_, v_inst_82_, v_inst_83_, v_a_84_, v_as_85_);
lean_dec(v_n_81_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorZero___redArg(uint8_t v_x_88_){
_start:
{
return v_x_88_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorZero___redArg___boxed(lean_object* v_x_89_){
_start:
{
uint8_t v_x_25__boxed_90_; uint8_t v_res_91_; lean_object* v_r_92_; 
v_x_25__boxed_90_ = lean_unbox(v_x_89_);
v_res_91_ = l_Vector_instDecidableForallVectorZero___redArg(v_x_25__boxed_90_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorZero(lean_object* v_00_u03b1_93_, lean_object* v_P_94_, uint8_t v_x_95_){
_start:
{
return v_x_95_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorZero___boxed(lean_object* v_00_u03b1_96_, lean_object* v_P_97_, lean_object* v_x_98_){
_start:
{
uint8_t v_x_28__boxed_99_; uint8_t v_res_100_; lean_object* v_r_101_; 
v_x_28__boxed_99_ = lean_unbox(v_x_98_);
v_res_100_ = l_Vector_instDecidableForallVectorZero(v_00_u03b1_96_, v_P_97_, v_x_28__boxed_99_);
v_r_101_ = lean_box(v_res_100_);
return v_r_101_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorSucc___redArg(uint8_t v_inst_102_){
_start:
{
return v_inst_102_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorSucc___redArg___boxed(lean_object* v_inst_103_){
_start:
{
uint8_t v_inst_8__boxed_104_; uint8_t v_res_105_; lean_object* v_r_106_; 
v_inst_8__boxed_104_ = lean_unbox(v_inst_103_);
v_res_105_ = l_Vector_instDecidableForallVectorSucc___redArg(v_inst_8__boxed_104_);
v_r_106_ = lean_box(v_res_105_);
return v_r_106_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableForallVectorSucc(lean_object* v_00_u03b1_107_, lean_object* v_n_108_, lean_object* v_P_109_, uint8_t v_inst_110_){
_start:
{
return v_inst_110_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableForallVectorSucc___boxed(lean_object* v_00_u03b1_111_, lean_object* v_n_112_, lean_object* v_P_113_, lean_object* v_inst_114_){
_start:
{
uint8_t v_inst_11__boxed_115_; uint8_t v_res_116_; lean_object* v_r_117_; 
v_inst_11__boxed_115_ = lean_unbox(v_inst_114_);
v_res_116_ = l_Vector_instDecidableForallVectorSucc(v_00_u03b1_111_, v_n_112_, v_P_113_, v_inst_11__boxed_115_);
lean_dec(v_n_112_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorZero___redArg(uint8_t v_inst_118_){
_start:
{
return v_inst_118_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorZero___redArg___boxed(lean_object* v_inst_119_){
_start:
{
uint8_t v_inst_47__boxed_120_; uint8_t v_res_121_; lean_object* v_r_122_; 
v_inst_47__boxed_120_ = lean_unbox(v_inst_119_);
v_res_121_ = l_Vector_instDecidableExistsVectorZero___redArg(v_inst_47__boxed_120_);
v_r_122_ = lean_box(v_res_121_);
return v_r_122_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorZero(lean_object* v_00_u03b1_123_, lean_object* v_P_124_, uint8_t v_inst_125_){
_start:
{
return v_inst_125_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorZero___boxed(lean_object* v_00_u03b1_126_, lean_object* v_P_127_, lean_object* v_inst_128_){
_start:
{
uint8_t v_inst_50__boxed_129_; uint8_t v_res_130_; lean_object* v_r_131_; 
v_inst_50__boxed_129_ = lean_unbox(v_inst_128_);
v_res_130_ = l_Vector_instDecidableExistsVectorZero(v_00_u03b1_126_, v_P_127_, v_inst_50__boxed_129_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorSucc___redArg(uint8_t v_inst_132_){
_start:
{
if (v_inst_132_ == 0)
{
uint8_t v___x_133_; 
v___x_133_ = 1;
return v___x_133_;
}
else
{
uint8_t v___x_134_; 
v___x_134_ = 0;
return v___x_134_;
}
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorSucc___redArg___boxed(lean_object* v_inst_135_){
_start:
{
uint8_t v_inst_34__boxed_136_; uint8_t v_res_137_; lean_object* v_r_138_; 
v_inst_34__boxed_136_ = lean_unbox(v_inst_135_);
v_res_137_ = l_Vector_instDecidableExistsVectorSucc___redArg(v_inst_34__boxed_136_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT uint8_t l_Vector_instDecidableExistsVectorSucc(lean_object* v_00_u03b1_139_, lean_object* v_n_140_, lean_object* v_P_141_, uint8_t v_inst_142_){
_start:
{
uint8_t v___x_143_; 
v___x_143_ = l_Vector_instDecidableExistsVectorSucc___redArg(v_inst_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Vector_instDecidableExistsVectorSucc___boxed(lean_object* v_00_u03b1_144_, lean_object* v_n_145_, lean_object* v_P_146_, lean_object* v_inst_147_){
_start:
{
uint8_t v_inst_41__boxed_148_; uint8_t v_res_149_; lean_object* v_r_150_; 
v_inst_41__boxed_148_ = lean_unbox(v_inst_147_);
v_res_149_ = l_Vector_instDecidableExistsVectorSucc(v_00_u03b1_144_, v_n_145_, v_P_146_, v_inst_41__boxed_148_);
lean_dec(v_n_145_);
v_r_150_ = lean_box(v_res_149_);
return v_r_150_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Count(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Find(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_OfFn(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Fin_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Vector_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_OfFn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Fin_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Vector_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Count(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Find(uint8_t builtin);
lean_object* initialize_Init_Data_Array_OfFn(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Fin_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Vector_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_OfFn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Fin_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Vector_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
