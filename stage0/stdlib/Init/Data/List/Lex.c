// Lean compiler output
// Module: Init.Data.List.Lex
// Imports: import Init.Data.Order.Lemmas public import Init.Data.BEq public import Init.Data.Ord.Basic public import Init.Data.Function public import Init.Data.Order.Classes public import Init.Ext public import Init.NotationExtra import Init.ByCases import Init.Data.Bool import Init.Data.List.Nat.TakeDrop import Init.Data.List.Sublist import Init.Data.List.TakeDrop import Init.Data.Nat.Lemmas import Init.TacticsExtra import Init.Data.Order.LemmasExtra import Init.Data.Nat.Compare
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_lex_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_lex_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_isEqv_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_isEqv_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_lex_match__1_splitter___redArg(lean_object* v_l_u2081_1_, lean_object* v_l_u2082_2_, lean_object* v_h__1_3_, lean_object* v_h__2_4_, lean_object* v_h__3_5_){
_start:
{
if (lean_obj_tag(v_l_u2081_1_) == 0)
{
lean_dec(v_h__3_5_);
if (lean_obj_tag(v_l_u2082_2_) == 0)
{
lean_object* v___x_6_; 
lean_dec(v_h__1_3_);
v___x_6_ = lean_apply_1(v_h__2_4_, v_l_u2082_2_);
return v___x_6_;
}
else
{
lean_object* v_head_7_; lean_object* v_tail_8_; lean_object* v___x_9_; 
lean_dec(v_h__2_4_);
v_head_7_ = lean_ctor_get(v_l_u2082_2_, 0);
lean_inc(v_head_7_);
v_tail_8_ = lean_ctor_get(v_l_u2082_2_, 1);
lean_inc(v_tail_8_);
lean_dec_ref_known(v_l_u2082_2_, 2);
v___x_9_ = lean_apply_2(v_h__1_3_, v_head_7_, v_tail_8_);
return v___x_9_;
}
}
else
{
lean_dec(v_h__1_3_);
if (lean_obj_tag(v_l_u2082_2_) == 0)
{
lean_object* v___x_10_; 
lean_dec(v_h__3_5_);
v___x_10_ = lean_apply_1(v_h__2_4_, v_l_u2081_1_);
return v___x_10_;
}
else
{
lean_object* v_head_11_; lean_object* v_tail_12_; lean_object* v_head_13_; lean_object* v_tail_14_; lean_object* v___x_15_; 
lean_dec(v_h__2_4_);
v_head_11_ = lean_ctor_get(v_l_u2081_1_, 0);
lean_inc(v_head_11_);
v_tail_12_ = lean_ctor_get(v_l_u2081_1_, 1);
lean_inc(v_tail_12_);
lean_dec_ref_known(v_l_u2081_1_, 2);
v_head_13_ = lean_ctor_get(v_l_u2082_2_, 0);
lean_inc(v_head_13_);
v_tail_14_ = lean_ctor_get(v_l_u2082_2_, 1);
lean_inc(v_tail_14_);
lean_dec_ref_known(v_l_u2082_2_, 2);
v___x_15_ = lean_apply_4(v_h__3_5_, v_head_11_, v_tail_12_, v_head_13_, v_tail_14_);
return v___x_15_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_lex_match__1_splitter(lean_object* v_00_u03b1_16_, lean_object* v_motive_17_, lean_object* v_l_u2081_18_, lean_object* v_l_u2082_19_, lean_object* v_h__1_20_, lean_object* v_h__2_21_, lean_object* v_h__3_22_){
_start:
{
if (lean_obj_tag(v_l_u2081_18_) == 0)
{
lean_dec(v_h__3_22_);
if (lean_obj_tag(v_l_u2082_19_) == 0)
{
lean_object* v___x_23_; 
lean_dec(v_h__1_20_);
v___x_23_ = lean_apply_1(v_h__2_21_, v_l_u2082_19_);
return v___x_23_;
}
else
{
lean_object* v_head_24_; lean_object* v_tail_25_; lean_object* v___x_26_; 
lean_dec(v_h__2_21_);
v_head_24_ = lean_ctor_get(v_l_u2082_19_, 0);
lean_inc(v_head_24_);
v_tail_25_ = lean_ctor_get(v_l_u2082_19_, 1);
lean_inc(v_tail_25_);
lean_dec_ref_known(v_l_u2082_19_, 2);
v___x_26_ = lean_apply_2(v_h__1_20_, v_head_24_, v_tail_25_);
return v___x_26_;
}
}
else
{
lean_dec(v_h__1_20_);
if (lean_obj_tag(v_l_u2082_19_) == 0)
{
lean_object* v___x_27_; 
lean_dec(v_h__3_22_);
v___x_27_ = lean_apply_1(v_h__2_21_, v_l_u2081_18_);
return v___x_27_;
}
else
{
lean_object* v_head_28_; lean_object* v_tail_29_; lean_object* v_head_30_; lean_object* v_tail_31_; lean_object* v___x_32_; 
lean_dec(v_h__2_21_);
v_head_28_ = lean_ctor_get(v_l_u2081_18_, 0);
lean_inc(v_head_28_);
v_tail_29_ = lean_ctor_get(v_l_u2081_18_, 1);
lean_inc(v_tail_29_);
lean_dec_ref_known(v_l_u2081_18_, 2);
v_head_30_ = lean_ctor_get(v_l_u2082_19_, 0);
lean_inc(v_head_30_);
v_tail_31_ = lean_ctor_get(v_l_u2082_19_, 1);
lean_inc(v_tail_31_);
lean_dec_ref_known(v_l_u2082_19_, 2);
v___x_32_ = lean_apply_4(v_h__3_22_, v_head_28_, v_tail_29_, v_head_30_, v_tail_31_);
return v___x_32_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_isEqv_match__1_splitter___redArg(lean_object* v_x_33_, lean_object* v_x_34_, lean_object* v_x_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_, lean_object* v_h__3_38_){
_start:
{
if (lean_obj_tag(v_x_33_) == 0)
{
lean_dec(v_h__2_37_);
if (lean_obj_tag(v_x_34_) == 0)
{
lean_object* v___x_39_; 
lean_dec(v_h__3_38_);
v___x_39_ = lean_apply_1(v_h__1_36_, v_x_35_);
return v___x_39_;
}
else
{
lean_object* v___x_40_; 
lean_dec(v_h__1_36_);
v___x_40_ = lean_apply_5(v_h__3_38_, v_x_33_, v_x_34_, v_x_35_, lean_box(0), lean_box(0));
return v___x_40_;
}
}
else
{
lean_dec(v_h__1_36_);
if (lean_obj_tag(v_x_34_) == 0)
{
lean_object* v___x_41_; 
lean_dec(v_h__2_37_);
v___x_41_ = lean_apply_5(v_h__3_38_, v_x_33_, v_x_34_, v_x_35_, lean_box(0), lean_box(0));
return v___x_41_;
}
else
{
lean_object* v_head_42_; lean_object* v_tail_43_; lean_object* v_head_44_; lean_object* v_tail_45_; lean_object* v___x_46_; 
lean_dec(v_h__3_38_);
v_head_42_ = lean_ctor_get(v_x_33_, 0);
lean_inc(v_head_42_);
v_tail_43_ = lean_ctor_get(v_x_33_, 1);
lean_inc(v_tail_43_);
lean_dec_ref_known(v_x_33_, 2);
v_head_44_ = lean_ctor_get(v_x_34_, 0);
lean_inc(v_head_44_);
v_tail_45_ = lean_ctor_get(v_x_34_, 1);
lean_inc(v_tail_45_);
lean_dec_ref_known(v_x_34_, 2);
v___x_46_ = lean_apply_5(v_h__2_37_, v_head_42_, v_tail_43_, v_head_44_, v_tail_45_, v_x_35_);
return v___x_46_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lex_0__List_isEqv_match__1_splitter(lean_object* v_00_u03b1_47_, lean_object* v_motive_48_, lean_object* v_x_49_, lean_object* v_x_50_, lean_object* v_x_51_, lean_object* v_h__1_52_, lean_object* v_h__2_53_, lean_object* v_h__3_54_){
_start:
{
if (lean_obj_tag(v_x_49_) == 0)
{
lean_dec(v_h__2_53_);
if (lean_obj_tag(v_x_50_) == 0)
{
lean_object* v___x_55_; 
lean_dec(v_h__3_54_);
v___x_55_ = lean_apply_1(v_h__1_52_, v_x_51_);
return v___x_55_;
}
else
{
lean_object* v___x_56_; 
lean_dec(v_h__1_52_);
v___x_56_ = lean_apply_5(v_h__3_54_, v_x_49_, v_x_50_, v_x_51_, lean_box(0), lean_box(0));
return v___x_56_;
}
}
else
{
lean_dec(v_h__1_52_);
if (lean_obj_tag(v_x_50_) == 0)
{
lean_object* v___x_57_; 
lean_dec(v_h__2_53_);
v___x_57_ = lean_apply_5(v_h__3_54_, v_x_49_, v_x_50_, v_x_51_, lean_box(0), lean_box(0));
return v___x_57_;
}
else
{
lean_object* v_head_58_; lean_object* v_tail_59_; lean_object* v_head_60_; lean_object* v_tail_61_; lean_object* v___x_62_; 
lean_dec(v_h__3_54_);
v_head_58_ = lean_ctor_get(v_x_49_, 0);
lean_inc(v_head_58_);
v_tail_59_ = lean_ctor_get(v_x_49_, 1);
lean_inc(v_tail_59_);
lean_dec_ref_known(v_x_49_, 2);
v_head_60_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_head_60_);
v_tail_61_ = lean_ctor_get(v_x_50_, 1);
lean_inc(v_tail_61_);
lean_dec_ref_known(v_x_50_, 2);
v___x_62_ = lean_apply_5(v_h__2_53_, v_head_58_, v_tail_59_, v_head_60_, v_tail_61_, v_x_51_);
return v___x_62_;
}
}
}
}
lean_object* runtime_initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BEq(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Function(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_NotationExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_LemmasExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Compare(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Lex(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Function(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_TakeDrop(builtin);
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
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_LemmasExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Lex(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_BEq(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Function(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_NotationExtra(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* initialize_Init_Data_Order_LemmasExtra(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Compare(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Lex(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Function(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_TakeDrop(builtin);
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
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_LemmasExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Lex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Lex(builtin);
}
#ifdef __cplusplus
}
#endif
