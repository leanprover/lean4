// Lean compiler output
// Module: Init.Data.String.Lemmas.Pattern.Find.Basic
// Imports: public import Init.Data.String.Slice.Pattern public import Init.Data.String.Search public import Init.Data.String.Lemmas.Pattern.Basic import all Init.Data.String.Slice.Pattern import all Init.Data.String.Search import Init.Data.Iterators.Lemmas.Consumers.Loop import Init.Data.String.Lemmas.Order import Init.Data.String.Lemmas.Basic import Init.Data.String.OrderInstances import Init.Data.Int.OfNat import Init.Grind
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
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__List_findSome_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__List_findSome_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v_startPos_4_; lean_object* v_endPos_5_; lean_object* v___x_6_; 
lean_dec(v_h__1_2_);
v_startPos_4_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_startPos_4_);
v_endPos_5_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_endPos_5_);
lean_dec_ref_known(v_x_1_, 2);
v___x_6_ = lean_apply_2(v_h__2_3_, v_startPos_4_, v_endPos_5_);
return v___x_6_;
}
else
{
lean_object* v_startPos_7_; lean_object* v_endPos_8_; lean_object* v___x_9_; 
lean_dec(v_h__2_3_);
v_startPos_7_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_startPos_7_);
v_endPos_8_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_endPos_8_);
lean_dec_ref_known(v_x_1_, 2);
v___x_9_ = lean_apply_2(v_h__1_2_, v_startPos_7_, v_endPos_8_);
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter(lean_object* v_s_10_, lean_object* v_motive_11_, lean_object* v_x_12_, lean_object* v_h__1_13_, lean_object* v_h__2_14_){
_start:
{
if (lean_obj_tag(v_x_12_) == 0)
{
lean_object* v_startPos_15_; lean_object* v_endPos_16_; lean_object* v___x_17_; 
lean_dec(v_h__1_13_);
v_startPos_15_ = lean_ctor_get(v_x_12_, 0);
lean_inc(v_startPos_15_);
v_endPos_16_ = lean_ctor_get(v_x_12_, 1);
lean_inc(v_endPos_16_);
lean_dec_ref_known(v_x_12_, 2);
v___x_17_ = lean_apply_2(v_h__2_14_, v_startPos_15_, v_endPos_16_);
return v___x_17_;
}
else
{
lean_object* v_startPos_18_; lean_object* v_endPos_19_; lean_object* v___x_20_; 
lean_dec(v_h__2_14_);
v_startPos_18_ = lean_ctor_get(v_x_12_, 0);
lean_inc(v_startPos_18_);
v_endPos_19_ = lean_ctor_get(v_x_12_, 1);
lean_inc(v_endPos_19_);
lean_dec_ref_known(v_x_12_, 2);
v___x_20_ = lean_apply_2(v_h__1_13_, v_startPos_18_, v_endPos_19_);
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter___boxed(lean_object* v_s_21_, lean_object* v_motive_22_, lean_object* v_x_23_, lean_object* v_h__1_24_, lean_object* v_h__2_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_find_x3f_match__1_splitter(v_s_21_, v_motive_22_, v_x_23_, v_h__1_24_, v_h__2_25_);
lean_dec_ref(v_s_21_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter___redArg(lean_object* v_x_27_, lean_object* v_h__1_28_, lean_object* v_h__2_29_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_object* v_startPos_30_; lean_object* v_endPos_31_; lean_object* v___x_32_; 
lean_dec(v_h__1_28_);
v_startPos_30_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_startPos_30_);
v_endPos_31_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_endPos_31_);
lean_dec_ref_known(v_x_27_, 2);
v___x_32_ = lean_apply_2(v_h__2_29_, v_startPos_30_, v_endPos_31_);
return v___x_32_;
}
else
{
lean_object* v_startPos_33_; lean_object* v_endPos_34_; lean_object* v___x_35_; 
lean_dec(v_h__2_29_);
v_startPos_33_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_startPos_33_);
v_endPos_34_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_endPos_34_);
lean_dec_ref_known(v_x_27_, 2);
v___x_35_ = lean_apply_2(v_h__1_28_, v_startPos_33_, v_endPos_34_);
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter(lean_object* v_s_36_, lean_object* v_motive_37_, lean_object* v_x_38_, lean_object* v_h__1_39_, lean_object* v_h__2_40_){
_start:
{
if (lean_obj_tag(v_x_38_) == 0)
{
lean_object* v_startPos_41_; lean_object* v_endPos_42_; lean_object* v___x_43_; 
lean_dec(v_h__1_39_);
v_startPos_41_ = lean_ctor_get(v_x_38_, 0);
lean_inc(v_startPos_41_);
v_endPos_42_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_endPos_42_);
lean_dec_ref_known(v_x_38_, 2);
v___x_43_ = lean_apply_2(v_h__2_40_, v_startPos_41_, v_endPos_42_);
return v___x_43_;
}
else
{
lean_object* v_startPos_44_; lean_object* v_endPos_45_; lean_object* v___x_46_; 
lean_dec(v_h__2_40_);
v_startPos_44_ = lean_ctor_get(v_x_38_, 0);
lean_inc(v_startPos_44_);
v_endPos_45_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_endPos_45_);
lean_dec_ref_known(v_x_38_, 2);
v___x_46_ = lean_apply_2(v_h__1_39_, v_startPos_44_, v_endPos_45_);
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter___boxed(lean_object* v_s_47_, lean_object* v_motive_48_, lean_object* v_x_49_, lean_object* v_h__1_50_, lean_object* v_h__2_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_Pattern_Model_find_x3f__eq__some__iff_match__1__2_splitter(v_s_47_, v_motive_48_, v_x_49_, v_h__1_50_, v_h__2_51_);
lean_dec_ref(v_s_47_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter___redArg(lean_object* v_x_53_, lean_object* v_h__1_54_, lean_object* v_h__2_55_){
_start:
{
if (lean_obj_tag(v_x_53_) == 0)
{
lean_object* v_startPos_56_; lean_object* v_endPos_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_65_; 
lean_dec(v_h__1_54_);
v_startPos_56_ = lean_ctor_get(v_x_53_, 0);
v_endPos_57_ = lean_ctor_get(v_x_53_, 1);
v_isSharedCheck_65_ = !lean_is_exclusive(v_x_53_);
if (v_isSharedCheck_65_ == 0)
{
v___x_59_ = v_x_53_;
v_isShared_60_ = v_isSharedCheck_65_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_endPos_57_);
lean_inc(v_startPos_56_);
lean_dec(v_x_53_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_65_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v___x_62_; 
if (v_isShared_60_ == 0)
{
v___x_62_ = v___x_59_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v_startPos_56_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_endPos_57_);
v___x_62_ = v_reuseFailAlloc_64_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
lean_object* v___x_63_; 
v___x_63_ = lean_apply_2(v_h__2_55_, v___x_62_, lean_box(0));
return v___x_63_;
}
}
}
else
{
lean_object* v_startPos_66_; lean_object* v_endPos_67_; lean_object* v___x_68_; 
lean_dec(v_h__2_55_);
v_startPos_66_ = lean_ctor_get(v_x_53_, 0);
lean_inc(v_startPos_66_);
v_endPos_67_ = lean_ctor_get(v_x_53_, 1);
lean_inc(v_endPos_67_);
lean_dec_ref_known(v_x_53_, 2);
v___x_68_ = lean_apply_2(v_h__1_54_, v_startPos_66_, v_endPos_67_);
return v___x_68_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter(lean_object* v_s_69_, lean_object* v_motive_70_, lean_object* v_x_71_, lean_object* v_h__1_72_, lean_object* v_h__2_73_){
_start:
{
if (lean_obj_tag(v_x_71_) == 0)
{
lean_object* v_startPos_74_; lean_object* v_endPos_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_83_; 
lean_dec(v_h__1_72_);
v_startPos_74_ = lean_ctor_get(v_x_71_, 0);
v_endPos_75_ = lean_ctor_get(v_x_71_, 1);
v_isSharedCheck_83_ = !lean_is_exclusive(v_x_71_);
if (v_isSharedCheck_83_ == 0)
{
v___x_77_ = v_x_71_;
v_isShared_78_ = v_isSharedCheck_83_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_endPos_75_);
lean_inc(v_startPos_74_);
lean_dec(v_x_71_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_83_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
lean_object* v___x_80_; 
if (v_isShared_78_ == 0)
{
v___x_80_ = v___x_77_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_startPos_74_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v_endPos_75_);
v___x_80_ = v_reuseFailAlloc_82_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
lean_object* v___x_81_; 
v___x_81_ = lean_apply_2(v_h__2_73_, v___x_80_, lean_box(0));
return v___x_81_;
}
}
}
else
{
lean_object* v_startPos_84_; lean_object* v_endPos_85_; lean_object* v___x_86_; 
lean_dec(v_h__2_73_);
v_startPos_84_ = lean_ctor_get(v_x_71_, 0);
lean_inc(v_startPos_84_);
v_endPos_85_ = lean_ctor_get(v_x_71_, 1);
lean_inc(v_endPos_85_);
lean_dec_ref_known(v_x_71_, 2);
v___x_86_ = lean_apply_2(v_h__1_72_, v_startPos_84_, v_endPos_85_);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter___boxed(lean_object* v_s_87_, lean_object* v_motive_88_, lean_object* v_x_89_, lean_object* v_h__1_90_, lean_object* v_h__2_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__String_Slice_contains_match__1_splitter(v_s_87_, v_motive_88_, v_x_89_, v_h__1_90_, v_h__2_91_);
lean_dec_ref(v_s_87_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__List_findSome_x3f_match__1_splitter___redArg(lean_object* v_x_93_, lean_object* v_h__1_94_, lean_object* v_h__2_95_){
_start:
{
if (lean_obj_tag(v_x_93_) == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; 
lean_dec(v_h__1_94_);
v___x_96_ = lean_box(0);
v___x_97_ = lean_apply_1(v_h__2_95_, v___x_96_);
return v___x_97_;
}
else
{
lean_object* v_val_98_; lean_object* v___x_99_; 
lean_dec(v_h__2_95_);
v_val_98_ = lean_ctor_get(v_x_93_, 0);
lean_inc(v_val_98_);
lean_dec_ref_known(v_x_93_, 1);
v___x_99_ = lean_apply_1(v_h__1_94_, v_val_98_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Pattern_Find_Basic_0__List_findSome_x3f_match__1_splitter(lean_object* v_00_u03b2_100_, lean_object* v_motive_101_, lean_object* v_x_102_, lean_object* v_h__1_103_, lean_object* v_h__2_104_){
_start:
{
if (lean_obj_tag(v_x_102_) == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_dec(v_h__1_103_);
v___x_105_ = lean_box(0);
v___x_106_ = lean_apply_1(v_h__2_104_, v___x_105_);
return v___x_106_;
}
else
{
lean_object* v_val_107_; lean_object* v___x_108_; 
lean_dec(v_h__2_104_);
v_val_107_ = lean_ctor_get(v_x_102_, 0);
lean_inc(v_val_107_);
lean_dec_ref_known(v_x_102_, 1);
v___x_108_ = lean_apply_1(v_h__1_103_, v_val_107_);
return v___x_108_;
}
}
}
lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Pattern_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Pattern_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Pattern_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* initialize_Init_Grind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Pattern_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Lemmas_Pattern_Find_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
