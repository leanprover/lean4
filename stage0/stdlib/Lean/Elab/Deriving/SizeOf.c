// Lean compiler output
// Module: Lean.Elab.Deriving.SizeOf
// Imports: public import Lean.Meta.SizeOf public import Lean.Elab.Deriving.Basic import Lean.Elab.Deriving.Util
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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isInductiveCore(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkSizeOfInstances(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_liftTermElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
struct lean_results_1 l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__0_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "SizeOf"};
static const lean_object* l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__0_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__0_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__1_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__0_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(65, 190, 244, 45, 165, 196, 61, 198)}};
static const lean_object* l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__1_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__1_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__2_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__2_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__2_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg(lean_object* v_declName_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_env_5_; uint8_t v___x_6_; uint8_t v_tag_7_; lean_object* v___x_8_; 
v___x_4_ = lean_st_ref_get(v___y_2_);
v_env_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_env_5_);
lean_dec(v___x_4_);
v___x_6_ = l_Lean_isInductiveCore(v_env_5_, v_declName_1_);
lean_dec_ref(v_env_5_);
v_tag_7_ = 0;
v___x_8_ = lean_box(v___x_6_);
struct lean_results_1 _res = {v___x_8_, v_tag_7_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg___boxed(lean_object* v_declName_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg(v_declName_9_, v___y_10_);
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
lean_dec(v___y_10_);
lean_dec(v_declName_9_);
return v_res_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1(lean_object* v_declName_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
return l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg(v_declName_13_, v___y_15_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___boxed(lean_object* v_declName_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1(v_declName_19_, v___y_20_, v___y_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v_declName_19_);
return v_res_23_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0(uint8_t v_____do__lift_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
if (v_____do__lift_24_ == 0)
{
uint8_t v___x_28_; uint8_t v_tag_29_; lean_object* v___x_30_; 
v___x_28_ = 1;
v_tag_29_ = 0;
v___x_30_ = lean_box(v___x_28_);
struct lean_results_1 _res = {v___x_30_, v_tag_29_};
return _res;
}
else
{
uint8_t v___x_31_; uint8_t v_tag_32_; lean_object* v___x_33_; 
v___x_31_ = 0;
v_tag_32_ = 0;
v___x_33_ = lean_box(v___x_31_);
struct lean_results_1 _res = {v___x_33_, v_tag_32_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0___boxed(lean_object* v_____do__lift_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
uint8_t v_____do__lift_1306__boxed_38_; lean_object* v_res_39_; 
v_____do__lift_1306__boxed_38_ = lean_unbox(v_____do__lift_34_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0(v_____do__lift_1306__boxed_38_, v___y_35_, v___y_36_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2(lean_object* v_as_40_, size_t v_i_41_, size_t v_stop_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
uint8_t v___x_46_; 
v___x_46_ = lean_usize_dec_eq(v_i_41_, v_stop_42_);
if (v___x_46_ == 0)
{
uint8_t v___x_47_; lean_object* v___x_48_; lean_object* v___y_49_; uint8_t v___y_50_; 
v___x_47_ = 1;
v___x_48_ = lean_array_uget_borrowed(v_as_40_, v_i_41_);
{
struct lean_results_1 _res = l_Lean_isInductive___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__1___redArg(v___x_48_, v___y_44_);
v___y_49_ = _res.v0;
v___y_50_ = _res.v1;
}
if (v___y_50_ == 0)
{
uint8_t v___x_51_; 
v___x_51_ = lean_unbox(v___y_49_);
lean_dec(v___y_49_);
if (v___x_51_ == 0)
{
uint8_t v_tag_52_; lean_object* v___x_53_; 
v_tag_52_ = 0;
v___x_53_ = lean_box(v___x_47_);
struct lean_results_1 _res = {v___x_53_, v_tag_52_};
return _res;
}
else
{
size_t v___x_54_; size_t v___x_55_; 
v___x_54_ = ((size_t)1ULL);
v___x_55_ = lean_usize_add(v_i_41_, v___x_54_);
v_i_41_ = v___x_55_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_49_, v___y_50_};
return _res;
}
}
else
{
uint8_t v___x_58_; uint8_t v_tag_59_; lean_object* v___x_60_; 
v___x_58_ = 0;
v_tag_59_ = 0;
v___x_60_ = lean_box(v___x_58_);
struct lean_results_1 _res = {v___x_60_, v_tag_59_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2___boxed(lean_object* v_as_61_, lean_object* v_i_62_, lean_object* v_stop_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
size_t v_i_boxed_67_; size_t v_stop_boxed_68_; lean_object* v_res_69_; 
v_i_boxed_67_ = lean_unbox_usize(v_i_62_);
lean_dec(v_i_62_);
v_stop_boxed_68_ = lean_unbox_usize(v_stop_63_);
lean_dec(v_stop_63_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2(v_as_61_, v_i_boxed_67_, v_stop_boxed_68_, v___y_64_, v___y_65_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec_ref(v_as_61_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0(lean_object* v_a_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
return l_Lean_Meta_mkSizeOfInstances(v_a_70_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0___boxed(lean_object* v_a_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0(v_a_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0(lean_object* v_as_89_, size_t v_sz_90_, size_t v_i_91_, lean_object* v_b_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
uint8_t v___x_96_; 
v___x_96_ = lean_usize_dec_lt(v_i_91_, v_sz_90_);
if (v___x_96_ == 0)
{
uint8_t v_tag_97_; 
v_tag_97_ = 0;
struct lean_results_1 _res = {v_b_92_, v_tag_97_};
return _res;
}
else
{
lean_object* v___x_98_; lean_object* v_a_99_; lean_object* v___f_100_; lean_object* v___x_101_; lean_object* v___y_102_; uint8_t v___y_103_; 
v___x_98_ = lean_box(0);
v_a_99_ = lean_array_uget_borrowed(v_as_89_, v_i_91_);
lean_inc_n(v_a_99_, 2);
v___f_100_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___lam__0___boxed), 8, 1);
lean_closure_set(v___f_100_, 0, v_a_99_);
v___x_101_ = lean_alloc_closure((void*)(l_Lean_Elab_Command_liftTermElabM___boxed), 5, 2);
lean_closure_set(v___x_101_, 0, lean_box(0));
lean_closure_set(v___x_101_, 1, v___f_100_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(v_a_99_, v___x_101_, v___y_93_, v___y_94_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
if (v___y_103_ == 0)
{
size_t v___x_104_; size_t v___x_105_; 
lean_dec(v___y_102_);
v___x_104_ = ((size_t)1ULL);
v___x_105_ = lean_usize_add(v_i_91_, v___x_104_);
v_i_91_ = v___x_105_;
v_b_92_ = v___x_98_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_102_, v___y_103_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0___boxed(lean_object* v_as_108_, lean_object* v_sz_109_, lean_object* v_i_110_, lean_object* v_b_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
size_t v_sz_boxed_115_; size_t v_i_boxed_116_; lean_object* v_res_117_; 
v_sz_boxed_115_ = lean_unbox_usize(v_sz_109_);
lean_dec(v_sz_109_);
v_i_boxed_116_ = lean_unbox_usize(v_i_110_);
lean_dec(v_i_110_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0(v_as_108_, v_sz_boxed_115_, v_i_boxed_116_, v_b_111_, v___y_112_, v___y_113_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec_ref(v_as_108_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler(lean_object* v_declNames_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___y_133_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_136_ = lean_unsigned_to_nat(0u);
v___x_137_ = lean_array_get_size(v_declNames_118_);
v___x_138_ = lean_nat_dec_lt(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0(v___x_138_, v_a_119_, v_a_120_);
v___x_139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_139_, 0, _res.v0);
}
v___y_133_ = v___x_139_;
goto v___jp_132_;
}
else
{
if (v___x_138_ == 0)
{
goto v___jp_122_;
}
else
{
size_t v___x_140_; size_t v___x_141_; lean_object* v___y_142_; uint8_t v___y_143_; 
v___x_140_ = ((size_t)0ULL);
v___x_141_ = lean_usize_of_nat(v___x_137_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__2(v_declNames_118_, v___x_140_, v___x_141_, v_a_119_, v_a_120_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
uint8_t v___x_144_; lean_object* v___x_145_; 
v___x_144_ = lean_unbox(v___y_142_);
lean_dec(v___y_142_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___lam__0(v___x_144_, v_a_119_, v_a_120_);
v___x_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_145_, 0, _res.v0);
}
v___y_133_ = v___x_145_;
goto v___jp_132_;
}
else
{
struct lean_results_1 _res = {v___y_142_, v___y_143_};
return _res;
}
}
}
v___jp_122_:
{
uint8_t v___x_123_; lean_object* v___x_124_; size_t v_sz_125_; size_t v___x_126_; lean_object* v___y_127_; uint8_t v___y_128_; 
v___x_123_ = 1;
v___x_124_ = lean_box(0);
v_sz_125_ = lean_array_size(v_declNames_118_);
v___x_126_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_SizeOf_mkSizeOfHandler_spec__0(v_declNames_118_, v_sz_125_, v___x_126_, v___x_124_, v_a_119_, v_a_120_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
if (v___y_128_ == 0)
{
uint8_t v_tag_129_; lean_object* v___x_130_; 
lean_dec(v___y_127_);
v_tag_129_ = 0;
v___x_130_ = lean_box(v___x_123_);
struct lean_results_1 _res = {v___x_130_, v_tag_129_};
return _res;
}
else
{
uint8_t v_tag_131_; 
v_tag_131_ = 1;
struct lean_results_1 _res = {v___y_127_, v_tag_131_};
return _res;
}
}
v___jp_132_:
{
lean_object* v_a_134_; uint8_t v___x_135_; 
v_a_134_ = lean_ctor_get(v___y_133_, 0);
v___x_135_ = lean_unbox(v_a_134_);
if (v___x_135_ == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_133_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_133_);
lean_dec_ref(v___y_133_);
return _res;
}
else
{
lean_dec_ref(v___y_133_);
goto v___jp_122_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler___boxed(lean_object* v_declNames_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_SizeOf_mkSizeOfHandler(v_declNames_146_, v_a_147_, v_a_148_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec_ref(v_declNames_146_);
return v_res_150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__1_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_));
v___x_157_ = ((lean_object*)(l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn___closed__2_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_));
return l_Lean_Elab_registerDerivingHandler(v___x_156_, v___x_157_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2____boxed(lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2_();
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
return v_res_161_;
}
}
lean_object* runtime_initialize_Lean_Meta_SizeOf(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Deriving_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Deriving_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Deriving_SizeOf(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_SizeOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Deriving_SizeOf_0__Lean_Elab_Deriving_SizeOf_initFn_00___x40_Lean_Elab_Deriving_SizeOf_388027031____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Deriving_SizeOf(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_SizeOf(uint8_t builtin);
lean_object* initialize_Lean_Elab_Deriving_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Deriving_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Deriving_SizeOf(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_SizeOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Deriving_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_SizeOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Deriving_SizeOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Deriving_SizeOf(builtin);
}
#ifdef __cplusplus
}
#endif
